/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- EXTR (32-, 64-bit), including its alias ROR (immediate) (EXTR Rd, Rs, Rs, #imm).

import Arm.Decode
import Arm.Insts.Common
import Arm.Insts.CosimM

namespace DPI

open BitVec

/-- EXTR: `Rd = (Rn:Rm)<imms + datasize - 1 : imms>`. Illegal unless N = sf, op21 = 00, o0 = 0, and
    (for 32-bit) imms < 32. -/
@[state_simp_rules]
def exec_extract (inst : Extract_cls) (s : ArmState) : ArmState :=
  if inst.op21 ≠ 0b00#2 ∨ inst.o0 ≠ 0#1 ∨ inst.N ≠ inst.sf ∨
     (inst.sf = 0#1 ∧ lsb inst.imms 5 = 1#1) then
    write_err (StateError.Illegal s!"Illegal {inst} encountered!") s
  else
    let datasize := 32 <<< inst.sf.toNat
    let operand1 := read_gpr_zr datasize inst.Rn s
    let operand2 := read_gpr_zr datasize inst.Rm s
    let result : BitVec datasize := (operand1 ++ operand2).extractLsb' inst.imms.toNat datasize
    -- State Updates
    let s := write_gpr_zr datasize inst.Rd result s
    let s := write_pc ((read_pc s) + 4#64) s
    s

----------------------------------------------------------------------

/-- Generate random EXTR instructions (32- and 64-bit). -/
def Extract_cls.rand.go (sf : BitVec 1) : Cosim.CosimM (Option (BitVec 32)) := do
  let imms ← if sf = 1#1 then BitVec.rand 6 else (do let x ← BitVec.rand 5; pure (0#1 ++ x))
  let inst : Extract_cls :=
    { sf, op21 := 0b00#2, N := sf, o0 := 0#1, Rm := ← GPRIndex.rand, imms,
      Rn := ← GPRIndex.rand, Rd := ← GPRIndex.rand }
  pure (some inst.toBitVec32)

def Extract_cls.rand : List (Cosim.CosimM (Option (BitVec 32))) :=
  [Extract_cls.rand.go 0#1, Extract_cls.rand.go 1#1]

end DPI
