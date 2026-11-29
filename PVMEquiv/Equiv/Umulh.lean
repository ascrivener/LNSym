/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Msub

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem asl_Int_unsigned_run (t : SailState) (x : BitVec 64) :
    (asl_Int x true).run t = EStateM.Result.ok (↑x.toNat : Int) t := rfl

theorem subrange_umulh (a b : BitVec 64) :
    integer_subrange ((↑a.toNat : Int) * ↑b.toNat) 127 64
      = (a.zeroExtend 128 * b.zeroExtend 128).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [integer_subrange, Sail.get_slice_int, BitVec.toNat_mul]
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by rw [← Nat.pow_add]
  rw [← Int.natCast_mul]
  generalize a.toNat * b.toNat = p at hp ⊢
  simp only [Nat.shiftRight_eq_div_pow]
  have h1 : ((↑p : Int) % 680564733841876926926749214863536422912).toNat = p := by omega
  rw [h1]
  have h2 : p % 340282366920938463463374607431768211456 = p := by omega
  rw [h2]

theorem sail_umulh_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn Ra Rm : BitVec 5) :
    (decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm 1#1).run t =
      EStateM.Result.ok ()
        (sailSetX t Rd (((read_gpr_zr 64 Rn s).zeroExtend 128 * (read_gpr_zr 64 Rm s).zeroExtend 128).extractLsb' 64 64)) := by
  have hn := X_read_rel s t hrel Rn
  have hm := X_read_rel s t hrel Rm
  simp only [decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi,
    execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi]
  rw [run_bind_ok _ _ _ _ hn, run_bind_ok _ _ _ _ hm]
  have c : (1#1 == 1#1) = true := rfl
  simp only [c]
  rw [run_bind_ok _ _ _ _ (asl_Int_unsigned_run t _), run_bind_ok _ _ _ _ (asl_Int_unsigned_run t _)]
  simp only [pure_bind]
  rw [subrange_umulh, X_set_run]
  unfold sailSetX
  split <;> rfl

/-- **UMULH: LNSym ≡ sail-arm.** -/
theorem umulh_equiv (Rd Rn Ra Rm : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Data_processing_three_source_cls :=
      { sf := 1#1, op54 := 0#2, op31 := 0b110#3, Rm, o0 := 0#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst s
    ∃ t', (decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm 1#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_pc (read_pc s + 4#64)
      (write_gpr_zr 64 Rd (((read_gpr_zr 64 Rn s).zeroExtend 128 * (read_gpr_zr 64 Rm s).zeroExtend 128).extractLsb' 64 64) s) := by
    simp only [s', inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_mulh]
    simp [pc_gpr]
  refine ⟨_, sail_umulh_run s t hrel Rd Rn Ra Rm, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem umulh_equiv_default (Rd Rn Ra Rm : BitVec 5) :
    let inst : Data_processing_three_source_cls :=
      { sf := 1#1, op54 := 0#2, op31 := 0b110#3, Rm, o0 := 0#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst ArmState.default
    ∃ t', (decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm 1#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  umulh_equiv Rd Rn Ra Rm ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

#print axioms umulh_equiv
#print axioms umulh_equiv_default

end Equiv
