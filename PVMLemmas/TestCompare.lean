/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm.Exec
import PVMLemmas.Flags

/-!
# Step lemmas for TBZ/TBNZ and CCMP/CCMN (fork additions)

Kernel-only, like the rest of `PVMLemmas`.
-/

namespace PVMLemmas

open BitVec

/-- TBZ/TBNZ: the pc moves to `pc + SignExtend(imm14:'00')` when bit `b5:b40` of `X[Rt]` equals
    `op`, else to `pc + 4`; nothing else changes. -/
theorem exec_test_branch (i : Test_branch_cls) (s : ArmState) :
    exec_inst (.BR (.Test_branch i)) s =
      w StateField.PC
        (if ((read_gpr_zr 64 i.Rt s).getLsbD (i.b5 ++ i.b40).toNat == (i.op == 1#1)) = true then
          read_pc s + signExtend 64 (i.imm14 ++ 0b00#2)
        else read_pc s + 4#64) s := by
  simp only [exec_inst, BR.exec_test_branch, BR.Test_branch_inst.condition_holds,
    BR.Test_branch_inst.branch_taken_pc, write_pc]
  rfl

/-- CCMP/CCMN with valid fields: the flags become `Conditional_compare_inst.flags`, the pc moves
    on by 4, nothing else changes. -/
theorem exec_conditional_compare (i : Conditional_compare_cls) (s : ArmState)
    (hS : i.S = 1#1) (ho2 : i.o2 = 0#1) (ho3 : i.o3 = 0#1) :
    exec_inst (.DPR (.Conditional_compare i)) s =
      write_pstate (DPR.Conditional_compare_inst.flags i s) (write_pc (read_pc s + 4#64) s) := by
  simp [exec_inst, DPR.exec_conditional_compare, hS, ho2, ho3]

/-- CCMP, 64-bit register form, `cond` holding: the flags are those of `CMP Xn, Xm`. -/
theorem ccmp_flags_holds (i : Conditional_compare_cls) (s : ArmState) (hsf : i.sf = 1#1)
    (hop : i.op = 1#1) (himm : i.imm = 0#1) (hc : ConditionHolds i.cond s = true) :
    DPR.Conditional_compare_inst.flags i s =
      (AddWithCarry (read_gpr_zr 64 i.Rn s) (~~~read_gpr_zr 64 i.Rm s) 1#1).snd := by
  cases i
  simp only at hsf hop himm hc ⊢
  subst hsf hop himm
  simp [DPR.Conditional_compare_inst.flags, hc]
  rfl

/-- CCMP/CCMN, `cond` failing: the flags are the immediate `nzcv`. -/
theorem ccmp_flags_fails (i : Conditional_compare_cls) (s : ArmState)
    (hc : ConditionHolds i.cond s = false) :
    DPR.Conditional_compare_inst.flags i s =
      make_pstate (lsb i.nzcv 3) (lsb i.nzcv 2) (lsb i.nzcv 1) (lsb i.nzcv 0) := by
  simp [DPR.Conditional_compare_inst.flags, hc]

end PVMLemmas
