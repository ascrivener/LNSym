/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Fork addition (ascrivener/LNSym): CCMN, CCMP, register and immediate forms.
-/

-- CCMN, CCMP: 32- and 64-bit, register and immediate

import Arm.Decode
import Arm.State
import Arm.Insts.Common
import Arm.BitVec
import Arm.Insts.CosimM

namespace DPR

open BitVec

/-- The flags CCMN/CCMP set: those of the comparison when `cond` holds, else `nzcv`.
    Arm ARM: CCMP computes `AddWithCarry(op1, NOT(op2), '1')`, CCMN `AddWithCarry(op1, op2, '0')`;
    the immediate form takes `op2 = ZeroExtend(imm5)`. -/
@[state_simp_rules]
def Conditional_compare_inst.flags (inst : Conditional_compare_cls) (s : ArmState) : PState :=
  let datasize := if inst.sf = 1#1 then 64 else 32
  let operand1 := read_gpr_zr datasize inst.Rn s
  let operand2 := if inst.imm = 1#1 then zeroExtend datasize inst.Rm
                  else read_gpr_zr datasize inst.Rm s
  if ConditionHolds inst.cond s then
    if inst.op = 1#1 then (AddWithCarry operand1 (~~~operand2) 1#1).snd
    else (AddWithCarry operand1 operand2 0#1).snd
  else
    make_pstate (lsb inst.nzcv 3) (lsb inst.nzcv 2) (lsb inst.nzcv 1) (lsb inst.nzcv 0)

@[state_simp_rules]
def exec_conditional_compare (inst : Conditional_compare_cls) (s : ArmState) : ArmState :=
  -- Arm ARM: S = 0, o2 = 1 or o3 = 1 is UNALLOCATED.
  if inst.S = 1#1 ∧ inst.o2 = 0#1 ∧ inst.o3 = 0#1 then
    let flags := Conditional_compare_inst.flags inst s
    let s := write_pc ((read_pc s) + 4#64) s
    write_pstate flags s
  else
    write_err
      (StateError.Unimplemented
        s!"Unsupported DPR.Conditional_compare_cls {inst} encountered in exec_inst!") s

/-- Generate random instructions of the DPR.Conditional_compare class. -/
def Conditional_compare_cls.rand : Cosim.CosimM (Option (BitVec 32)) := do
  let inst : Conditional_compare_cls :=
    { sf    := ← BitVec.rand 1,
      op    := ← BitVec.rand 1,
      S     := 1#1,
      Rm    := ← GPRIndex.rand,
      cond  := ← BitVec.rand 4,
      imm   := ← BitVec.rand 1,
      o2    := 0#1,
      Rn    := ← GPRIndex.rand,
      o3    := 0#1,
      nzcv  := ← BitVec.rand 4 }
  pure (some (inst.toBitVec32))

end DPR
