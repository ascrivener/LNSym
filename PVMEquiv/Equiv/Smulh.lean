/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Umulh
import Equiv.AslInt

/-!
# SMULH: LNSym ≡ sail-arm

This proof depends on the `asl_Int` patch applied by `scripts/regen-sail-arm.sh`. Without the patch,
sail-arm's signed `asl_Int` truncates negative values to 0 and the model computes the wrong
SMULH, so this theorem would be false (see PVM-NOTES.md and `Equiv/AslInt.lean`).
-/

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem asl_Int_signed_run (t : SailState) (x : BitVec 64) :
    (asl_Int x false).run t = EStateM.Result.ok x.toInt t := rfl

theorem subrange_smulh (a b : BitVec 64) :
    integer_subrange (a.toInt * b.toInt) 127 64
      = (a.signExtend 128 * b.signExtend 128).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [integer_subrange, Sail.get_slice_int, BitVec.signExtend, BitVec.toNat_mul]
  generalize a.toInt = x
  generalize b.toInt = y
  have hM : (340282366920938463463374607431768211456 : Int) ≠ 0 := by decide
  have hx0 := Int.emod_nonneg x hM
  have hy0 := Int.emod_nonneg y hM
  have hprod : (x % 340282366920938463463374607431768211456).toNat
        * (y % 340282366920938463463374607431768211456).toNat
        % 340282366920938463463374607431768211456
      = ((x * y) % 340282366920938463463374607431768211456).toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hM), Int.mul_emod x y]
    rfl
  rw [hprod]
  generalize x * y = q
  simp only [Nat.shiftRight_eq_div_pow]
  omega

theorem sail_smulh_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn Ra Rm : BitVec 5) :
    (decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm 0#1).run t =
      EStateM.Result.ok ()
        (sailSetX t Rd (((read_gpr_zr 64 Rn s).signExtend 128 * (read_gpr_zr 64 Rm s).signExtend 128).extractLsb' 64 64)) := by
  have hn := X_read_rel s t hrel Rn
  have hm := X_read_rel s t hrel Rm
  simp only [decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi,
    execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi]
  rw [run_bind_ok _ _ _ _ hn, run_bind_ok _ _ _ _ hm]
  have c : (0#1 == 1#1) = false := rfl
  simp only [c]
  rw [run_bind_ok _ _ _ _ (asl_Int_signed_run t _), run_bind_ok _ _ _ _ (asl_Int_signed_run t _)]
  simp only [pure_bind]
  rw [subrange_smulh, X_set_run]
  unfold sailSetX
  split <;> rfl

/-- **SMULH: LNSym ≡ sail-arm** (with the `asl_Int` patch). -/
theorem smulh_equiv (Rd Rn Ra Rm : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Data_processing_three_source_cls :=
      { sf := 1#1, op54 := 0#2, op31 := 0b010#3, Rm, o0 := 0#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst s
    ∃ t', (decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm 0#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_pc (read_pc s + 4#64)
      (write_gpr_zr 64 Rd (((read_gpr_zr 64 Rn s).signExtend 128 * (read_gpr_zr 64 Rm s).signExtend 128).extractLsb' 64 64) s) := by
    simp only [s', inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_mulh]
    simp [pc_gpr]
  refine ⟨_, sail_smulh_run s t hrel Rd Rn Ra Rm, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem smulh_equiv_default (Rd Rn Ra Rm : BitVec 5) :
    let inst : Data_processing_three_source_cls :=
      { sf := 1#1, op54 := 0#2, op31 := 0b010#3, Rm, o0 := 0#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst ArmState.default
    ∃ t', (decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm 0#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  smulh_equiv Rd Rn Ra Rm ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

#print axioms smulh_equiv
#print axioms smulh_equiv_default

end Equiv
