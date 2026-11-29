/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Msub

/-!
# 32-bit register access on both sides

sail-arm's `X_read n 32` reads the low 32 bits and `X_set n 32 v` writes `v` zero-extended to 64
bits; LNSym's `read_gpr_zr 32` / `write_gpr_zr 32` do the same. These lemmas reduce the 32-bit
forms to the 64-bit ones used by `ArmSailRel`.
-/

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem X_read32_rel (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (r : BitVec 5) :
    (X_read (↑r.toNat) 32).run t = EStateM.Result.ok (read_gpr_zr 32 r s) t := by
  have hr := r.isLt
  have hb : ((↑r.toNat ≥b (0:Int)) && (↑r.toNat : Int) ≤b 31) = true := by simp; omega
  have hw : (32 == 8 || (32 == 16 || (32 == 32 || 32 == 64))) = true := by decide
  simp only [X_read, Armv9.sail_assert, PreSail.sail_assert, hb, hw, ite_true]
  by_cases h : r.toNat < 31
  · have hne : ((↑r.toNat : Int) != 31) = true := by simp; omega
    have hx := hrel.1 ⟨r.toNat, h⟩
    rw [sailX_eq_regVal] at hx
    have hg := get_R_run t ⟨r.toNat, h⟩
    simp only [Int.toNat_natCast] at hg ⊢
    simp only [EStateM.run] at hg ⊢
    simp only [hne, ite_true, bind, EStateM.bind, pure, EStateM.pure]
    rw [hg, hx]
    have hofNat : BitVec.ofNat 5 r.toNat = r := by simp
    have hne' : r ≠ 31#5 := by intro e; subst e; simp at h
    simp only [read_gpr_zr, hne', ne_eq, not_false_eq_true, ite_true, _root_.read_gpr]
    rw [hofNat]
    congr 1
  · have hr31 : r = 31#5 := by apply BitVec.eq_of_toNat_eq; simp; omega
    subst hr31
    simp [read_gpr_zr, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, Zeros]

theorem X_set32_run (t : SailState) (r : BitVec 5) (v : BitVec 32) :
    (X_set (↑r.toNat) 32 v).run t = EStateM.Result.ok () (sailSetX t r (v.setWidth 64)) := by
  have hr := r.isLt
  have hb : ((↑r.toNat ≥b (0:Int)) && (↑r.toNat : Int) ≤b 31) = true := by simp; omega
  have hw : (32 == 32 || 32 == 64) = true := by decide
  simp only [X_set, Armv9.sail_assert, PreSail.sail_assert, hb, hw, ite_true, EStateM.run, bind,
    EStateM.bind, pure, EStateM.pure, sailSetX]
  by_cases h : r.toNat < 31
  · have hne : ((↑r.toNat : Int) != 31) = true := by simp; omega
    have := set_R_run t (v.setWidth 64) ⟨r.toNat, h⟩
    simp only [EStateM.run] at this
    simp only [hne, ite_true, h, dite_true, Int.toNat_natCast]
    have hz : Sail.BitVec.zeroExtend v 64 = v.setWidth 64 := by simp [Sail.BitVec.zeroExtend]
    rw [hz, this]
  · have hr31 : r.toNat = 31 := by omega
    simp [hr31]; rfl

/-- LNSym's 32-bit register write is the 64-bit write of the zero-extended value. -/
theorem write_gpr_zr32 (Rd : BitVec 5) (v : BitVec 32) (s : ArmState) :
    write_gpr_zr 32 Rd v s = write_gpr_zr 64 Rd (v.setWidth 64) s := by
  simp [write_gpr_zr, _root_.write_gpr]

end Equiv

#print axioms Equiv.X_read32_rel
#print axioms Equiv.X_set32_run

namespace Equiv
open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

theorem subrange_sub_mul32 (a b c : BitVec 32) :
    BitVec.setWidth 32 (integer_subrange ((↑c.toNat : Int) - (↑a.toNat * ↑b.toNat)) ((↑(32:Nat) : Int) - 1) 0)
      = c - a * b := by
  apply BitVec.eq_of_toNat_eq
  simp [integer_subrange, Sail.get_slice_int, BitVec.toNat_sub, BitVec.toNat_mul]
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  rw [← Int.natCast_mul]
  generalize a.toNat * b.toNat = p
  omega

theorem sail_msub32_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn Ra Rm : BitVec 5) :
    (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra 1#1 Rm 0#1).run t =
      EStateM.Result.ok ()
        (sailSetX t Rd ((read_gpr_zr 32 Ra s - read_gpr_zr 32 Rn s * read_gpr_zr 32 Rm s).setWidth 64)) := by
  have hn := X_read32_rel s t hrel Rn
  have hm := X_read32_rel s t hrel Rm
  have ha := X_read32_rel s t hrel Ra
  show EStateM.run (do
      let operand1 ← X_read (↑Rn.toNat) 32
      let operand2 ← X_read (↑Rm.toNat) 32
      let operand3 ← X_read (↑Ra.toNat) 32
      let _ ← Armv9.undefined_int ()
      X_set (↑Rd.toNat) 32 (BitVec.setWidth 32 (integer_subrange
        ((↑operand3.toNat : Int) - (↑operand1.toNat * ↑operand2.toNat)) ((↑(32:Nat) : Int) - 1) 0))) t = _
  rw [run_bind_ok _ _ _ _ hn, run_bind_ok _ _ _ _ hm, run_bind_ok _ _ _ _ ha,
    run_bind_ok _ _ _ _ (undefined_int_run t)]
  simp only [subrange_sub_mul32]
  rw [X_set32_run]

/-- **MSUB (32-bit): LNSym ≡ sail-arm.** `Xd` ends up holding the zero-extended 32-bit result on both sides. -/
theorem msub32_equiv (Rd Rn Ra Rm : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Data_processing_three_source_cls :=
      { sf := 0#1, op54 := 0#2, op31 := 0b000#3, Rm, o0 := 1#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst s
    ∃ t', (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra 1#1 Rm 0#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_pc (read_pc s + 4#64)
      (write_gpr_zr 64 Rd ((read_gpr_zr 32 Ra s - read_gpr_zr 32 Rn s * read_gpr_zr 32 Rm s).setWidth 64) s) := by
    rw [← write_gpr_zr32]
    simp only [s', inst, DPR.exec_data_processing_three_source, DPR.exec_data_processing_msub]
    simp
    rw [write_gpr_zr32, pc_gpr]
  refine ⟨_, sail_msub32_run s t hrel Rd Rn Ra Rm, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem msub32_equiv_default (Rd Rn Ra Rm : BitVec 5) :
    let inst : Data_processing_three_source_cls :=
      { sf := 0#1, op54 := 0#2, op31 := 0b000#3, Rm, o0 := 1#1, Ra, Rn, Rd }
    let s' := DPR.exec_data_processing_three_source inst ArmState.default
    ∃ t', (decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra 1#1 Rm 0#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  msub32_equiv Rd Rn Ra Rm ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

end Equiv

#print axioms Equiv.msub32_equiv
#print axioms Equiv.msub32_equiv_default
