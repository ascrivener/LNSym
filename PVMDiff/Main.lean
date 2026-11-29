/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm

/-!
# Differential tests: LNSym vs sail-arm's C emulator

`pvmdiff gen N tests.bin lnsym.txt` draws `N` random instructions (the integer DPI, DPR and
hint generators, branch templates, plus load/store templates whose base register points into a 16-byte scratch
window), random register and flag inputs, and writes:
* `tests.bin`: the inputs, in the layout read by `harness.sail` (sail-arm's C emulator);
* `lnsym.txt`: LNSym's result for each test, one line per test, in the harness's output format.

`scripts/pvmdiff-compare.py` compares the two outputs.
-/

open BitVec

namespace PVMDiff

def CODE    : BitVec 64 := 0x1000#64
def SCRATCH : BitVec 64 := 0x80000000#64

structure Test where
  inst : BitVec 32
  gpr  : Array (BitVec 64)   -- X0..X30
  nzcv : BitVec 4
  mem0 : BitVec 64
  mem1 : BitVec 64
deriving Inhabited

def field (x : BitVec 32) (lo len : Nat) : Nat := (x.toNat >>> lo) % (2 ^ len)

/-- A load/store template: unsigned-offset or register-offset, GPR only, aligned within the
    scratch window. The base register gets `SCRATCH`. A register offset gets 0 or 1 when it is
    scaled (S = 1) and 0 or the access size when it is not (S = 0), so every access is aligned:
    sail-arm's harness runs at EL3 with the MMU off, where memory is Device and an unaligned
    access faults, while LNSym does not model alignment. Returns the encoding, Rn, and Rm with
    the offset value to give it. -/
def randLdst : IO (BitVec 32 × Nat × Option (Nat × Nat)) := do
  let rn ← IO.rand 0 30
  let rt ← IO.rand 0 30
  -- (size, opc) pairs LNSym supports for GPRs, stores and loads, plus sign-extending loads
  let forms : List (Nat × Nat) :=
    [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(2,2)]
  let (size, opc) := forms[← IO.rand 0 (forms.length - 1)]!
  if (← IO.rand 0 1) == 0 then
    let imm12 ← IO.rand 0 1
    -- size | 111 | V=0 | 01 | opc | imm12 | Rn | Rt
    let inst : BitVec 32 := BitVec.ofNat 2 size ++ 0b111#3 ++ 0#1 ++ 0b01#2 ++ BitVec.ofNat 2 opc ++
      BitVec.ofNat 12 imm12 ++ BitVec.ofNat 5 rn ++ BitVec.ofNat 5 rt
    pure (inst, rn, none)
  else
    let rm ← IO.rand 0 30
    let rm := if rm == rn then (rn + 1) % 31 else rm
    let sbit ← IO.rand 0 1
    let off := (← IO.rand 0 1) * (if sbit == 1 then 1 else 2 ^ size)
    -- size | 111 | V=0 | 00 | opc | 1 | Rm | option=011 (LSL) | S | 10 | Rn | Rt
    let inst : BitVec 32 := BitVec.ofNat 2 size ++ 0b111#3 ++ 0#1 ++ 0b00#2 ++ BitVec.ofNat 2 opc ++
      1#1 ++ BitVec.ofNat 5 rm ++ 0b011#3 ++ BitVec.ofNat 1 sbit ++ 0b10#2 ++ BitVec.ofNat 5 rn ++
      BitVec.ofNat 5 rt
    pure (inst, rn, some (rm, off))

/-- A branch template. Upstream's `BR.rand` only generates hints, so the branches LNSym implements
    are drawn here: B, BL, B.cond (with random NZCV), CBZ/CBNZ (W and X), TBZ/TBNZ (W and X
    forms, any bit), BR and RET. -/
def randBranch : IO (BitVec 32) := do
  match ← IO.rand 0 4 with
  | 0 =>  -- op | 00101 | imm26
    pure (BitVec.ofNat 1 (← IO.rand 0 1) ++ 0b00101#5 ++ BitVec.ofNat 26 (← IO.rand 0 (2 ^ 26 - 1)))
  | 1 =>  -- 0101010 | 0 | imm19 | 0 | cond
    pure (0b0101010#7 ++ 0#1 ++ BitVec.ofNat 19 (← IO.rand 0 (2 ^ 19 - 1)) ++ 0#1 ++
      BitVec.ofNat 4 (← IO.rand 0 15))
  | 2 =>  -- sf | 011010 | op | imm19 | Rt
    pure (BitVec.ofNat 1 (← IO.rand 0 1) ++ 0b011010#6 ++ BitVec.ofNat 1 (← IO.rand 0 1) ++
      BitVec.ofNat 19 (← IO.rand 0 (2 ^ 19 - 1)) ++ BitVec.ofNat 5 (← IO.rand 0 31))
  | 3 =>  -- b5 | 011011 | op | b40 | imm14 | Rt   (TBZ op = 0, TBNZ op = 1)
    pure (BitVec.ofNat 1 (← IO.rand 0 1) ++ 0b011011#6 ++ BitVec.ofNat 1 (← IO.rand 0 1) ++
      BitVec.ofNat 5 (← IO.rand 0 31) ++ BitVec.ofNat 14 (← IO.rand 0 (2 ^ 14 - 1)) ++
      BitVec.ofNat 5 (← IO.rand 0 31))
  | _ =>  -- 1101011 | opc (BR 0000, RET 0010) | 11111 | 000000 | Rn | 00000
    let opc : BitVec 4 := if (← IO.rand 0 1) == 0 then 0b0000#4 else 0b0010#4
    pure (0b1101011#7 ++ opc ++ 0b11111#5 ++ 0#6 ++ BitVec.ofNat 5 (← IO.rand 0 31) ++ 0#5)

def randInst (gens : Array (Cosim.CosimM (Option (BitVec 32)))) :
    IO (BitVec 32 × Option (Nat × Option (Nat × Nat))) := do
  if (← IO.rand 0 3) == 0 then
    let (i, rn, rm) ← randLdst
    pure (i, some (rn, rm))
  else if (← IO.rand 0 5) == 0 then
    pure (← randBranch, none)
  else
    let rec go (k : Nat) : IO (BitVec 32) := do
      match k with
      | 0 => pure 0xd503201f#32  -- NOP
      | k + 1 =>
        let g := gens[← IO.rand 0 (gens.size - 1)]!
        match ← g.run with
        | some i => pure i
        | none => go k
    pure (← go 20, none)

def randTest (gens : Array (Cosim.CosimM (Option (BitVec 32)))) : IO Test := do
  let (inst, ldst) ← randInst gens
  let mut gpr : Array (BitVec 64) := #[]
  for _ in [0:31] do gpr := gpr.push (← Cosim.rand_operand)
  match ldst with
  | some (rn, rm) =>
    gpr := gpr.set! rn SCRATCH
    match rm with
    | some (m, off) => gpr := gpr.set! m (BitVec.ofNat 64 off)
    | none => pure ()
  | none => pure ()
  pure { inst, gpr, nzcv := ← BitVec.rand 4, mem0 := ← BitVec.rand 64, mem1 := ← BitVec.rand 64 }

def le64 (x : BitVec 64) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:8] do b := b.push (UInt8.ofNat ((x.toNat >>> (8 * i)) % 256))
  pure b

def encode (ts : Array Test) : ByteArray := Id.run do
  let mut b := le64 (BitVec.ofNat 64 ts.size)
  for t in ts do
    b := b ++ le64 (t.inst.setWidth 64)
    for r in t.gpr do b := b ++ le64 r
    b := b ++ le64 (t.nzcv.setWidth 64) ++ le64 t.mem0 ++ le64 t.mem1
  pure b

def hex (x : BitVec n) : String := "0x" ++ x.toHex

def runLNSym (i : Nat) (t : Test) : String := Id.run do
  let mut s := Cosim.init_cosim_state
  s := Cosim.init_flags t.nzcv s
  for r in [0:31] do s := write_gpr 64 (BitVec.ofNat 5 r) t.gpr[r]! s
  s := write_mem_bytes 8 SCRATCH t.mem0 s
  s := write_mem_bytes 8 (SCRATCH + 8#64) t.mem1 s
  s := set_program s (def_program [(CODE, t.inst)])
  s := write_pc CODE s
  let s' := stepi s
  if read_err s' != StateError.None then
    return s!"T {i} ERR"
  let nzcv := read_flag .N s' ++ read_flag .Z s' ++ read_flag .C s' ++ read_flag .V s'
  let mut out := s!"T {i} PC={hex (read_pc s')} NZCV={hex nzcv}"
  for r in [0:31] do out := out ++ s!" X{r}={hex (read_gpr 64 (BitVec.ofNat 5 r) s')}"
  out := out ++ s!" M0={hex (read_mem_bytes 8 SCRATCH s')} M1={hex (read_mem_bytes 8 (SCRATCH + 8#64) s')}"
  pure out

end PVMDiff

open PVMDiff in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", n, bin, txt] =>
    let gens := (DPI.rand ++ DPR.rand ++ BR.rand).toArray
    let mut ts : Array Test := #[]
    for _ in [0:n.toNat!] do ts := ts.push (← randTest gens)
    IO.FS.writeBinFile bin (encode ts)
    let lines := (List.range ts.size).map fun i => runLNSym i ts[i]!
    IO.FS.writeFile txt (String.intercalate "\n" lines ++ "\n")
    -- the instruction words, for reporting
    IO.FS.writeFile (txt ++ ".insts") (String.intercalate "\n" (ts.toList.map fun t => hex t.inst) ++ "\n")
    -- the full inputs, so a mismatch report can name them
    let inputLine (t : Test) : String :=
      s!"inst={hex t.inst} NZCV={hex t.nzcv} M0={hex t.mem0} M1={hex t.mem1} " ++
        String.intercalate " " ((List.range 31).map fun r => s!"X{r}={hex t.gpr[r]!}")
    IO.FS.writeFile (txt ++ ".inputs") (String.intercalate "\n" (ts.toList.map inputLine) ++ "\n")
    pure 0
  | _ =>
    IO.eprintln "usage: pvmdiff gen N tests.bin lnsym.txt"
    pure 1
