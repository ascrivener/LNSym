/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Witness

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem undefined_int_run (t : SailState) :
    (Armv9.undefined_int ()).run t = EStateM.Result.ok (0 : Int) t := rfl

theorem subrange_sub_mul (a b c : BitVec 64) :
    BitVec.setWidth 64 (integer_subrange ((↑c.toNat : Int) - (↑a.toNat * ↑b.toNat)) ((↑(64:Nat) : Int) - 1) 0)
      = c - a * b := by
  apply BitVec.eq_of_toNat_eq
  simp [integer_subrange, Sail.get_slice_int, BitVec.toNat_sub, BitVec.toNat_mul]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  rw [← Int.natCast_mul]
  generalize a.toNat * b.toNat = p
  omega

/-- **Reusable:** writing `Rd` (LNSym, XZR-aware) plus the PC on one side and `R_Rd` on the other
    preserves the relation. -/
theorem rel_write (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd : BitVec 5) (v pc : BitVec 64) :
    ArmSailRel (write_pc pc (write_gpr_zr 64 Rd v s)) (sailSetX t Rd v) := by
  have hpc : ∀ (j : BitVec 5) (s₀ : ArmState), _root_.read_gpr 64 j (write_pc pc s₀) = _root_.read_gpr 64 j s₀ := by
    intro j s₀; simp only [_root_.read_gpr, write_pc]; rw [r_of_w_different (by simp)]
  constructor
  · intro k
    rw [sailX_eq_regVal, hpc]
    have hk := hrel.1 k
    rw [sailX_eq_regVal] at hk
    unfold sailSetX
    by_cases h : Rd.toNat < 31
    · have hne : Rd ≠ 31#5 := by intro e; subst e; simp at h
      simp only [h, dite_true, regVal_setVal, write_gpr_zr, hne, ne_eq, not_false_eq_true, ite_true]
      by_cases hkd : k = ⟨Rd.toNat, h⟩
      · subst hkd
        have : BitVec.ofNat 5 Rd.toNat = Rd := by simp
        simp only [_root_.read_gpr, _root_.write_gpr, BitVec.setWidth_eq, ite_true]
        rw [this, r_of_w_same]
      · have hne' : BitVec.ofNat 5 k.val ≠ Rd := by
          intro e; apply hkd; apply Fin.ext; show k.val = Rd.toNat; rw [← e]; simp; have := k.isLt; omega
        simp only [hkd, ite_false, hk]
        simp only [_root_.read_gpr, _root_.write_gpr]
        rw [r_of_w_different (by simp [hne'])]
    · have hr31 : Rd = 31#5 := by apply BitVec.eq_of_toNat_eq; have := Rd.isLt; simp; omega
      subst hr31
      simp only [show ¬((31#5).toNat < 31) by decide, dite_false, write_gpr_zr, ne_eq,
        not_true_eq_false, ite_false, hk]
  · have hflag : ∀ f, read_flag f (write_pc pc (write_gpr_zr 64 Rd v s)) = read_flag f s := by
      intro f; simp only [write_gpr_zr]; split <;>
        simp [read_flag, _root_.write_gpr, write_pc, r_of_w_different]
    simp only [hflag]
    unfold sailSetX
    split
    · unfold sailNZCV; rw [setVal_PSTATE]; exact hrel.2
    · exact hrel.2

theorem err_write (s : ArmState) (herr : read_err s = StateError.None) (Rd : BitVec 5) (v pc : BitVec 64) :
    read_err (write_pc pc (write_gpr_zr 64 Rd v s)) = StateError.None := by
  simp only [write_gpr_zr]; split <;>
    simp [read_err, _root_.write_gpr, write_pc, r_of_w_different] <;> simpa [read_err] using herr

theorem pc_write (s : ArmState) (Rd : BitVec 5) (v pc : BitVec 64) :
    read_pc (write_pc pc (write_gpr_zr 64 Rd v s)) = pc := by
  simp [read_pc, write_pc, r_of_w_same]

theorem pc_gpr (s : ArmState) (Rd : BitVec 5) (v : BitVec 64) :
    read_pc (write_gpr_zr 64 Rd v s) = read_pc s := by
  simp only [write_gpr_zr]; split <;> simp [read_pc, _root_.write_gpr, r_of_w_different]

theorem sail_msub64_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn Ra Rm : BitVec 5) :
    (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra 1#1 Rm 1#1).run t =
      EStateM.Result.ok ()
        (sailSetX t Rd (read_gpr_zr 64 Ra s - read_gpr_zr 64 Rn s * read_gpr_zr 64 Rm s)) := by
  have hn := X_read_rel s t hrel Rn
  have hm := X_read_rel s t hrel Rm
  have ha := X_read_rel s t hrel Ra
  show EStateM.run (do
      let operand1 ← X_read (↑Rn.toNat) 64
      let operand2 ← X_read (↑Rm.toNat) 64
      let operand3 ← X_read (↑Ra.toNat) 64
      let _ ← Armv9.undefined_int ()
      X_set (↑Rd.toNat) 64 (BitVec.setWidth 64 (integer_subrange
        ((↑operand3.toNat : Int) - (↑operand1.toNat * ↑operand2.toNat)) ((↑(64:Nat) : Int) - 1) 0))) t = _
  rw [run_bind_ok _ _ _ _ hn, run_bind_ok _ _ _ _ hm, run_bind_ok _ _ _ _ ha,
    run_bind_ok _ _ _ _ (undefined_int_run t)]
  simp only [subrange_sub_mul]
  rw [X_set_run]
  unfold sailSetX
  split <;> rfl

/-- **MSUB (64-bit): LNSym ≡ sail-arm.** -/
theorem msub64_equiv (Rd Rn Ra Rm : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Data_processing_three_source_cls :=
      { sf := 1#1, op54 := 0#2, op31 := 0b000#3, Rm, o0 := 1#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst s
    ∃ t', (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra 1#1 Rm 1#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_pc (read_pc s + 4#64)
      (write_gpr_zr 64 Rd (read_gpr_zr 64 Ra s - read_gpr_zr 64 Rn s * read_gpr_zr 64 Rm s) s) := by
    simp only [s', inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_msub]
    simp [pc_gpr]
  refine ⟨_, sail_msub64_run s t hrel Rd Rn Ra Rm, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem msub64_equiv_default (Rd Rn Ra Rm : BitVec 5) :
    let inst : Data_processing_three_source_cls :=
      { sf := 1#1, op54 := 0#2, op31 := 0b000#3, Rm, o0 := 1#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst ArmState.default
    ∃ t', (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra 1#1 Rm 1#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  msub64_equiv Rd Rn Ra Rm ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

#print axioms msub64_equiv
#print axioms msub64_equiv_default

end Equiv
