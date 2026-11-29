/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Add

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

/-- PSTATE with every field zero (`default`, BitVec fields are 0). -/
def pstate0 : ProcState := default

/-- R0–R30 zero, inserted on top of `base`. -/
def zeroGprs (base : Std.ExtDHashMap Register RegisterType) : Std.ExtDHashMap Register RegisterType :=
  (List.finRange 31).foldr (fun j m => m.insert (gprReg j) (cast (gprReg_type j).symm 0#64)) base

theorem get?_zeroGprs_foldr (l : List (Fin 31)) (base : Std.ExtDHashMap Register RegisterType)
    (k : Fin 31) (hk : k ∈ l) :
    (l.foldr (fun j m => m.insert (gprReg j) (cast (gprReg_type j).symm 0#64)) base).get? (gprReg k) =
      some (cast (gprReg_type k).symm 0#64) := by
  induction l with
  | nil => simp at hk
  | cons j l ih =>
    simp only [List.foldr_cons, Std.ExtDHashMap.get?_insert]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (gprReg j == gprReg k) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => hjk (gprReg_injective e)
      have hk' : k ∈ l := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hjk
        · exact h
      simp [hne, ih hk']

theorem get?_PSTATE_foldr (l : List (Fin 31)) (base : Std.ExtDHashMap Register RegisterType) :
    (l.foldr (fun j m => m.insert (gprReg j) (cast (gprReg_type j).symm 0#64)) base).get? Register.PSTATE =
      base.get? Register.PSTATE := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, Std.ExtDHashMap.get?_insert]
    have hne : (gprReg j == Register.PSTATE) = false := by
      simp only [beq_eq_false_iff_ne]; exact gprReg_ne_PSTATE j
    simp [hne, ih]

/-- A sail-arm state with R0–R30 = 0 and PSTATE all-zero. -/
def t₀ : SailState where
  regs := zeroGprs ((∅ : Std.ExtDHashMap Register RegisterType).insert Register.PSTATE pstate0)
  choiceState := ()
  mem := ∅
  tags := ()
  cycleCount := 0
  sailOutput := #[]

/-- **Satisfiability witness.** LNSym's all-zero state and `t₀` are related. -/
theorem rel_default_t₀ : ArmSailRel ArmState.default t₀ := by
  constructor
  · intro k
    rw [sailX_eq_regVal]
    unfold regVal t₀ zeroGprs
    rw [get?_zeroGprs_foldr _ _ k (List.mem_finRange k)]
    simp [_root_.read_gpr, r, ArmState.default, read_base_gpr, read_store]
  · unfold sailNZCV t₀ zeroGprs
    rw [get?_PSTATE_foldr]
    simp [read_flag, r, ArmState.default, read_base_flag, PState.zero, pstate0]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The pilot theorem applied to the witness (it is not vacuous). -/
theorem add64_equiv_default (Rd Rn Rm : BitVec 5) :
    let inst : Add_sub_shifted_reg_cls :=
      { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm, imm6 := 0#6, Rn, Rd }
    let s' := DPR.exec_add_sub_shifted_reg inst ArmState.default
    ∃ t', (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
              Rd Rn 0#6 Rm 0#2 0#1 0#1 1#1).run t₀ = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  add64_equiv Rd Rn Rm ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

#print axioms add64_equiv_default

/-- **Frames, exactly.** LNSym's ADD writes only `Rd` (via `write_gpr_zr`, so nothing for XZR) and
    the PC; sail-arm's writes only `R_Rd` (nothing for Rd = 31). Both post-states are given in full,
    which subsumes "everything else is unchanged" on each side. -/
theorem add64_exact (Rd Rn Rm : BitVec 5) (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) :
    let inst : Add_sub_shifted_reg_cls :=
      { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm, imm6 := 0#6, Rn, Rd }
    let v := read_gpr_zr 64 Rn s + read_gpr_zr 64 Rm s
    DPR.exec_add_sub_shifted_reg inst s = write_gpr_zr 64 Rd v (write_pc (read_pc s + 4#64) s) ∧
    (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
        Rd Rn 0#6 Rm 0#2 0#1 0#1 1#1).run t = EStateM.Result.ok () (sailSetX t Rd v) := by
  intro inst v
  refine ⟨?_, sail_add64_run s t hrel Rd Rn Rm⟩
  simp [inst, v, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg, fst_AddWithCarry_eq_add]

#print axioms add64_exact

end Equiv
