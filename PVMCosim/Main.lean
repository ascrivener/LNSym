/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm

/-!
# Load/store co-simulation on AArch64 hardware

Upstream's co-simulation (`Arm/Cosim.lean`) runs register-only instructions. This harness runs GPR
loads and stores, with **unaligned addresses and accesses that cross a page boundary** generated
on purpose, and compares LNSym with the hardware on X0–X30, NZCV and a 128-byte memory window.

* `pvmldst gen N DIR` writes `DIR/tests.S` (one test function per instruction, plus the table
  `pvm_ldst_tests`) and `DIR/inputs.txt`.
* Build `PVMCosim/ldst_driver.c` with `DIR/tests.S` and run it on `DIR/inputs.txt`, writing
  `DIR/machine.txt`.
* `pvmldst check DIR` runs each test in LNSym with the window at the address the driver reports,
  compares, prints each mismatch with its encoding and inputs, and exits 1 on any mismatch.

The window spans two pages, and window offset 64 is the first byte of the second page. Each
test picks a target address in the window. Half the time the access straddles offset 64, so it
crosses a page; otherwise the address is arbitrary, so usually unaligned. The base register is
then derived from the instruction's offset.

Half the tests use exactly the forms the recompiler's memory templates emit (`randTemplate`:
register-offset LDR/LDRS/STR with S = 0, the templates' own registers, a zero-extended 32-bit
index, and in-page unaligned targets, which are the native-path case). The other half cover every
GPR form LNSym implements:
* unsigned offset: STRB/STRH/STR, LDRB/LDRH/LDR, LDRSB/LDRSH/LDRSW;
* post-indexed (the same forms);
* register offset with LSL (option 011), S = 0 or 1;
* LDP/STP W and X, and LDPSW, in signed-offset, pre-indexed and post-indexed forms.

The generator avoids X18 (reserved on macOS) and SP as a base. It also avoids the CONSTRAINED
UNPREDICTABLE register overlaps: Rt = Rn with writeback, and Rt = Rt2 in a load pair. X18 is
not compared, since no test uses it as an operand.
-/

open BitVec

namespace PVMCosim

def WIN : Nat := 128
def BOUNDARY : Nat := 64   -- window offset of the second page's first byte

structure Test where
  inst   : BitVec 32
  gpr    : Array (BitVec 64)   -- X0..X30; relocated registers hold window-relative offsets
  relocs : List Nat
  nzcv   : BitVec 4
  mem    : Array (BitVec 8)    -- the window's initial bytes
deriving Inhabited

/-- A random register other than X18 and those in `avoid`. 31 is allowed only if `zr`. -/
partial def randReg (avoid : List Nat) (zr : Bool := true) : IO Nat := do
  let r ← IO.rand 0 (if zr then 31 else 30)
  if r == 18 || avoid.contains r then randReg avoid zr else pure r

/-- A target window offset for an access of `n` bytes: half the time crossing the page boundary,
    otherwise anywhere in [40, 88 - n]. -/
def randTarget (n : Nat) : IO Nat := do
  if n > 1 && (← IO.rand 0 1) == 0 then
    pure (BOUNDARY - (← IO.rand 1 (n - 1)))
  else
    IO.rand 40 (88 - n)

def sext (w : Nat) (x : Nat) : Int :=
  if x < 2 ^ (w - 1) then x else (x : Int) - 2 ^ w

/-- (size, opc) pairs LNSym supports for single GPR loads/stores. -/
def singleForms : List (Nat × Nat) :=
  [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(2,2)]

def pick (xs : List α) [Inhabited α] : IO α := do pure xs[← IO.rand 0 (xs.length - 1)]!

/-- An immediate field of `w` bits: small half the time, uniform otherwise. -/
def randImm (w : Nat) (small : Nat) : IO Nat := do
  if (← IO.rand 0 1) == 0 then IO.rand 0 small else IO.rand 0 (2 ^ w - 1)

/-- The forms the recompiler's memory templates emit (templates/mem.rs; lean-isa `ldstReg`):
    register offset `[Xn, Xm]`, option 011, S = 0, with
    * size/opc: LDRB/LDRH/LDR W/LDR X (opc 01), LDRSB/LDRSH/LDRSW to X (opc 10), STRB/STRH/STR W/
      STR X (opc 00);
    * registers as in the templates: access `[X20, X13]` with Rt in X0–X12 or X15, permission byte
      `LDRB W14, [X21, X14]`, slow path `LDRB W17, [X21|X20, X17]` and `STRB W15, [X20, X13]`;
    * Xm a zero-extended 32-bit guest address (edge values included).
    Native accesses never cross a 4 KiB page but are often unaligned, so the target is any in-page
    offset, with extra weight on accesses that end exactly at the page boundary. -/
def templateForms : List (Nat × Nat) :=
  [(0,1),(1,1),(2,1),(3,1),(0,2),(1,2),(2,2),(0,0),(1,0),(2,0),(3,0)]

def randTemplate : IO (BitVec 32 × Nat × Int × List (Nat × BitVec 64)) := do
  let (size, opc, rn, rm, rt) ← match ← IO.rand 0 5 with
    | 0 => pure (0, 1, 21, 14, 14)                       -- permission byte
    | 1 => do let rn ← pick [20, 21]; pure (0, 1, rn, 17, 17)  -- slow path, byte load
    | 2 => pure (0, 0, 20, 13, 15)                       -- slow path, byte store
    | _ => do                                            -- the access
      let (size, opc) ← pick templateForms
      let rt ← pick [0,1,2,3,4,5,6,7,8,9,10,11,12,15]
      pure (size, opc, 20, 13, rt)
  let n := 2 ^ size
  -- in-page target: anywhere not crossing the boundary, half the time ending exactly at it
  let a ← if (← IO.rand 0 1) == 0 then pure (BOUNDARY - n)
    else if (← IO.rand 0 1) == 0 then IO.rand 40 (BOUNDARY - n) else IO.rand BOUNDARY (88 - n)
  -- Xm: a zero-extended 32-bit guest address
  let xm : BitVec 64 := (← Cosim.rand_operand).setWidth 32 |>.setWidth 64
  let inst := BitVec.ofNat 2 size ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ BitVec.ofNat 2 opc ++ 1#1 ++
    BitVec.ofNat 5 rm ++ 0b011#3 ++ 0#1 ++ 0b10#2 ++ BitVec.ofNat 5 rn ++ BitVec.ofNat 5 rt
  pure (inst, rn, (a : Int) - (xm.toNat : Int), [(rm, xm)])

/-- A random load/store and the base register's window-relative value: half the time one of the
    recompiler's template forms, otherwise any GPR form LNSym implements. -/
def randInst : IO (BitVec 32 × Nat × Int × List (Nat × BitVec 64)) := do
  if (← IO.rand 0 1) == 0 then randTemplate else
  match ← IO.rand 0 3 with
  | 0 => -- unsigned offset: size | 111 | 0 | 01 | opc | imm12 | Rn | Rt
    let (size, opc) ← pick singleForms
    let rn ← randReg [] (zr := false)
    let rt ← randReg []
    let imm12 ← randImm 12 7
    let a ← randTarget (2 ^ size)
    let inst := BitVec.ofNat 2 size ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ BitVec.ofNat 2 opc ++
      BitVec.ofNat 12 imm12 ++ BitVec.ofNat 5 rn ++ BitVec.ofNat 5 rt
    pure (inst, rn, (a : Int) - (imm12 * 2 ^ size : Nat), [])
  | 1 => -- post-indexed: size | 111 | 0 | 00 | opc | 0 | imm9 | 01 | Rn | Rt  (Rt ≠ Rn)
    let (size, opc) ← pick singleForms
    let rn ← randReg [] (zr := false)
    let rt ← randReg [rn]
    let imm9 ← IO.rand 0 511
    let a ← randTarget (2 ^ size)
    let inst := BitVec.ofNat 2 size ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ BitVec.ofNat 2 opc ++ 0#1 ++
      BitVec.ofNat 9 imm9 ++ 0b01#2 ++ BitVec.ofNat 5 rn ++ BitVec.ofNat 5 rt
    pure (inst, rn, a, [])
  | 2 => -- register offset: size | 111 | 0 | 00 | opc | 1 | Rm | 011 | S | 10 | Rn | Rt
    let (size, opc) ← pick singleForms
    let rn ← randReg [] (zr := false)
    let rm ← randReg [rn] (zr := false)
    let rt ← randReg []
    let sbit ← IO.rand 0 1
    let shift := if sbit == 1 then size else 0
    -- Xm: a small signed offset half the time, otherwise any edge-biased value (the base then
    -- wraps around so that the effective address still lands on the target)
    let xm : BitVec 64 ← if (← IO.rand 0 1) == 0 then
        let k ← IO.rand 0 128
        pure (BitVec.ofInt 64 ((k : Int) - 64))
      else Cosim.rand_operand
    let a ← randTarget (2 ^ size)
    let inst := BitVec.ofNat 2 size ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ BitVec.ofNat 2 opc ++ 1#1 ++
      BitVec.ofNat 5 rm ++ 0b011#3 ++ BitVec.ofNat 1 sbit ++ 0b10#2 ++ BitVec.ofNat 5 rn ++
      BitVec.ofNat 5 rt
    pure (inst, rn, (a : Int) - ((xm <<< shift).toNat : Int), [(rm, xm)])
  | _ => -- pair: opc | 101 | 0 | mode | L | imm7 | Rt2 | Rn | Rt
    -- opc 00 = W, 10 = X, 01 = LDPSW (load only); mode 001 post, 010 signed offset, 011 pre
    let l ← IO.rand 0 1
    let opc ← pick (if l == 1 then [0, 2, 1] else [0, 2])
    let mode ← pick [1, 2, 3]
    let wback := mode != 2
    let rn ← randReg [] (zr := false)
    let rt ← randReg (if wback then [rn] else [])
    let rt2 ← randReg ((if wback then [rn] else []) ++ (if l == 1 then [rt] else []))
    let scale := 2 + (if opc == 2 then 1 else 0)
    let imm7 ← IO.rand 0 127
    let eff : Int := sext 7 imm7 * 2 ^ scale
    let a ← randTarget (2 * 2 ^ scale)
    let inst := BitVec.ofNat 2 opc ++ 0b101#3 ++ 0#1 ++ BitVec.ofNat 3 mode ++ BitVec.ofNat 1 l ++
      BitVec.ofNat 7 imm7 ++ BitVec.ofNat 5 rt2 ++ BitVec.ofNat 5 rn ++ BitVec.ofNat 5 rt
    pure (inst, rn, (if mode == 1 then (a : Int) else a - eff), [])

def randTest : IO Test := do
  let (inst, rn, base, fixed) ← randInst
  let mut gpr : Array (BitVec 64) := #[]
  for _ in [0:31] do gpr := gpr.push (← Cosim.rand_operand)
  for (r, v) in fixed do gpr := gpr.set! r v
  gpr := gpr.set! rn (BitVec.ofInt 64 base)
  let mut mem : Array (BitVec 8) := #[]
  for _ in [0:WIN] do mem := mem.push (← BitVec.rand 8)
  pure { inst, gpr, relocs := [rn], nzcv := ← BitVec.rand 4, mem }

/-! ### Text formats -/

def hexNat (n : Nat) : String := String.mk (Nat.toDigits 16 n)
def hex (x : BitVec n) : String := hexNat x.toNat
def hexByte (b : BitVec 8) : String :=
  let s := hexNat b.toNat
  if s.length == 1 then "0" ++ s else s

def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun a =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * a + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c ∧ c ≤ 'F' then some (16 * a + (c.toNat - 'A'.toNat + 10))
    else none) (some 0)

def inputLine (i : Nat) (t : Test) : String :=
  s!"{i} {t.relocs.length} " ++ String.intercalate " " (t.relocs.map toString) ++ " " ++
    String.intercalate " " (t.gpr.toList.map hex) ++ s!" {hex t.nzcv} " ++
    String.join (t.mem.toList.map hexByte)

def parseInput (line : String) : Option Test := do
  let ws := (line.splitOn " ").filter (· ≠ "")
  let nrel ← ws[1]? >>= String.toNat?
  let relocs ← (ws.drop 2 |>.take nrel).mapM String.toNat?
  let rest := ws.drop (2 + nrel)
  let gpr ← (rest.take 31).mapM parseHex
  let nzcv ← rest[31]? >>= parseHex
  let memS ← rest[32]?
  let mem ← (List.range WIN).mapM fun b => parseHex ((memS.drop (2 * b)).take 2).copy
  let inst := 0#32  -- not part of the input line; filled from tests.insts
  pure { inst, gpr := (gpr.map (BitVec.ofNat 64)).toArray, relocs, nzcv := BitVec.ofNat 4 nzcv,
         mem := (mem.map (BitVec.ofNat 8)).toArray }

/-! ### Assembly -/

/-- One test function: the GPR part of upstream's `Arm/Insts/Cosim/template.S`. -/
def testAsm (i : Nat) (inst : BitVec 32) : String :=
  let ldps := (List.range 15).reverse.map fun k =>
    if k == 0 then "  ldp x0, x1, [x0, 0]"
    else s!"  ldp x{2*k}, x{2*k+1}, [x0, 16*{k}]"
  let stps := ((List.range 15).reverse.filter (· ≠ 0)).map fun k =>
    s!"  stp x{2*k}, x{2*k+1}, [x0, 16*{k}]"
  String.intercalate "\n" <|
    [s!"  .balign 4", s!"pvm_t{i}:",
     "  stp x30, xzr, [sp, -16]!", "  stp x28, x29, [sp, -16]!", "  stp x26, x27, [sp, -16]!",
     "  stp x24, x25, [sp, -16]!", "  stp x22, x23, [sp, -16]!", "  stp x20, x21, [sp, -16]!",
     "  stp x18, x19, [sp, -16]!", "  stp x0, x1, [sp, -16]!",
     "  ldp x30, x29, [x0, 16*15]", "  lsl x29, x29, #28", "  msr nzcv, x29"] ++
    ldps ++
    [s!"  .inst 0x{hex inst}",
     "  stp x0, x1, [sp, -16]!", "  ldr x0, [sp, 16]",
     "  mrs x1, nzcv", "  lsr x1, x1, #28", "  and x1, x1, #0xF", "  stp x30, x1, [x0, 16*15]"] ++
    stps ++
    ["  ldp x2, x3, [sp], #16", "  stp x2, x3, [x0, 0]", "  add sp, sp, 16",
     "  ldp x18, x19, [sp], #16", "  ldp x20, x21, [sp], #16", "  ldp x22, x23, [sp], #16",
     "  ldp x24, x25, [sp], #16", "  ldp x26, x27, [sp], #16", "  ldp x28, x29, [sp], #16",
     "  ldp x30, xzr, [sp], #16", "  ret", ""]

def testsAsm (ts : Array Test) : String := Id.run do
  let mut out := "// Generated by `pvmldst gen`. Do not edit.\n  .text\n"
  for i in [0:ts.size] do out := out ++ testAsm i ts[i]!.inst ++ "\n"
  out := out ++ "  .data\n  .balign 8\n  .globl pvm_ldst_tests\npvm_ldst_tests:\n"
  for i in [0:ts.size] do out := out ++ s!"  .quad pvm_t{i}\n"
  pure out

/-! ### LNSym side -/

def CODE : BitVec 64 := 0x1000#64

/-- LNSym's X0–X30, NZCV and window bytes after the test, with the window at `base`. -/
def runLNSym (base : BitVec 64) (t : Test) : Option (Array (BitVec 64) × BitVec 4 × Array (BitVec 8)) := Id.run do
  let mut s := Cosim.init_cosim_state
  s := Cosim.init_flags t.nzcv s
  for r in [0:31] do
    let v := if t.relocs.contains r then t.gpr[r]! + base else t.gpr[r]!
    s := write_gpr 64 (BitVec.ofNat 5 r) v s
  for b in [0:WIN] do s := write_mem (base + BitVec.ofNat 64 b) t.mem[b]! s
  s := set_program s (def_program [(CODE, t.inst)])
  s := write_pc CODE s
  let s' := stepi s
  if read_err s' != StateError.None then return none
  let gpr := (List.range 31).toArray.map fun r => read_gpr 64 (BitVec.ofNat 5 r) s'
  let nzcv := read_flag .N s' ++ read_flag .Z s' ++ read_flag .C s' ++ read_flag .V s'
  let mem := (List.range WIN).toArray.map fun b => read_mem (base + BitVec.ofNat 64 b) s'
  pure (some (gpr, nzcv, mem))

def describe (i : Nat) (t : Test) (line : String) : String :=
  s!"  test {i} inst=0x{hex t.inst}\n  input: {line}"

def check (dir : String) : IO UInt32 := do
  let insts := (← IO.FS.lines (dir ++ "/tests.insts")).toList.filter (· ≠ "")
  let inputs := (← IO.FS.lines (dir ++ "/inputs.txt")).toList.filter (· ≠ "")
  let machine := (← IO.FS.lines (dir ++ "/machine.txt")).toList.filter (· ≠ "")
  let some hdr := machine[0]? | IO.eprintln "machine.txt is empty"; return 2
  let hw := (hdr.splitOn " ").filter (· ≠ "")
  let some baseN := hw[1]? >>= parseHex | IO.eprintln s!"bad header: {hdr}"; return 2
  let base := BitVec.ofNat 64 baseN
  IO.println s!"window at 0x{hex base}, page size {hw[3]?.getD "?"}"
  let results := machine.drop 1
  if results.length != inputs.length then
    IO.eprintln s!"MISMATCH: {inputs.length} tests but {results.length} machine results"
    return 1
  let mut bad := 0
  for i in [0:inputs.length] do
    let line := inputs[i]!
    let some t0 := parseInput line | IO.eprintln s!"bad input line {i}"; return 2
    let some instN := parseHex insts[i]! | IO.eprintln s!"bad inst line {i}"; return 2
    let t := { t0 with inst := BitVec.ofNat 32 instN }
    let ws := (results[i]!.splitOn " ").filter (· ≠ "")
    let some vals := (ws.drop 2 |>.take 32).mapM parseHex | IO.eprintln s!"bad result {i}"; return 2
    let some memS := ws[34]? | IO.eprintln s!"bad result {i}"; return 2
    let some hmem := (List.range WIN).mapM (fun b => parseHex ((memS.drop (2 * b)).take 2).copy)
      | IO.eprintln s!"bad result {i}"; return 2
    match runLNSym base t with
    | none =>
      bad := bad + 1
      IO.println s!"MISMATCH: LNSym error, hardware executed\n{describe i t line}"
    | some (gpr, nzcv, mem) =>
      let mut diffs : List String := []
      for r in [0:31] do
        if r != 18 && gpr[r]!.toNat != vals[r]! then
          diffs := diffs ++ [s!"X{r} lnsym=0x{hex gpr[r]!} hw=0x{hexNat vals[r]!}"]
      if nzcv.toNat != vals[31]! then
        diffs := diffs ++ [s!"NZCV lnsym=0x{hex nzcv} hw=0x{hexNat vals[31]!}"]
      for b in [0:WIN] do
        if mem[b]!.toNat != hmem[b]! then
          diffs := diffs ++ [s!"M[{b}] lnsym=0x{hexByte mem[b]!} hw=0x{hexNat hmem[b]!}"]
      if !diffs.isEmpty then
        bad := bad + 1
        IO.println s!"MISMATCH: {", ".intercalate diffs}\n{describe i t line}"
  IO.println s!"{inputs.length - bad}/{inputs.length} load/store tests agree"
  pure (if bad == 0 then 0 else 1)

end PVMCosim

open PVMCosim in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", n, dir] =>
    IO.FS.createDirAll dir
    let mut ts : Array Test := #[]
    for _ in [0:n.toNat!] do ts := ts.push (← randTest)
    IO.FS.writeFile (dir ++ "/tests.S") (testsAsm ts)
    IO.FS.writeFile (dir ++ "/tests.insts")
      (String.intercalate "\n" (ts.toList.map fun t => hex t.inst) ++ "\n")
    IO.FS.writeFile (dir ++ "/inputs.txt")
      (String.intercalate "\n" ((List.range ts.size).map fun i => inputLine i ts[i]!) ++ "\n")
    pure 0
  | ["check", dir] => check dir
  | _ =>
    IO.eprintln "usage: pvmldst gen N DIR | pvmldst check DIR"
    pure 2
