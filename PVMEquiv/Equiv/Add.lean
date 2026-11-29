/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Ops
import Equiv.Inj

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem AddWithCarry_fst_zero (a b : BitVec 64) : (Functions.AddWithCarry a b 0#1).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [Functions.AddWithCarry, integer_subrange, Sail.get_slice_int, Sail.BitVec.length]
  have ha := a.isLt; have hb := b.isLt
  rw [show ((↑a.toNat + ↑b.toNat : Int) % 36893488147419103232) = ↑((a.toNat + b.toNat) % 36893488147419103232)
    by omega, Int.toNat_natCast]
  omega

theorem shiftLeft_int_zero (x : BitVec 64) : x <<< (0 : Int) = x := by
  show BitVec.shiftLeft x 0 = x
  simp

theorem X_set_run (t : SailState) (r : BitVec 5) (v : BitVec 64) :
    (X_set (↑r.toNat) 64 v).run t =
      if h : r.toNat < 31 then EStateM.Result.ok () (setVal t ⟨r.toNat, h⟩ v)
      else EStateM.Result.ok () t := by
  have hr := r.isLt
  have hb : ((↑r.toNat ≥b (0:Int)) && (↑r.toNat : Int) ≤b 31) = true := by simp; omega
  have hw : (64 == 32 || 64 == 64) = true := by decide
  simp only [X_set, Armv9.sail_assert, PreSail.sail_assert, hb, hw, ite_true, EStateM.run, bind,
    EStateM.bind, pure, EStateM.pure]
  by_cases h : r.toNat < 31
  · have hne : ((↑r.toNat : Int) != 31) = true := by simp; omega
    have := set_R_run t v ⟨r.toNat, h⟩
    simp only [EStateM.run] at this
    simp only [hne, ite_true, h, dite_true, Int.toNat_natCast]
    have hz : Sail.BitVec.zeroExtend v 64 = v := by simp [Sail.BitVec.zeroExtend]
    rw [hz, this]
  · have hr31 : r.toNat = 31 := by omega
    simp [h, hr31]; rfl

/-- sail-arm's NZCV, if PSTATE is present. -/
def sailNZCV (t : SailState) : Option (BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1) :=
  (t.regs.get? Register.PSTATE).map fun p => (p.N, p.Z, p.C, p.V)

/-- LNSym's `s` and sail-arm's `t` agree on X0–X30 and NZCV (and t holds those registers). -/
def ArmSailRel (s : ArmState) (t : SailState) : Prop :=
  (∀ k : Fin 31, sailX t k = some (_root_.read_gpr 64 (BitVec.ofNat 5 k.val) s)) ∧
  sailNZCV t = some (read_flag .N s, read_flag .Z s, read_flag .C s, read_flag .V s)

theorem run_bind_ok {α β : Type} (x : SailM α) (f : α → SailM β) (t : SailState) (a : α)
    (h : x.run t = EStateM.Result.ok a t) : (x >>= f).run t = (f a).run t := by
  simp only [EStateM.run] at h ⊢
  simp only [bind, EStateM.bind, h]

theorem X_read_rel (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (r : BitVec 5) :
    (X_read (↑r.toNat) 64).run t = EStateM.Result.ok (read_gpr_zr 64 r s) t := by
  rw [X_read_run]
  have hr := r.isLt
  by_cases h : r.toNat < 31
  · have hx := hrel.1 ⟨r.toNat, h⟩
    rw [sailX_eq_regVal] at hx
    have hofNat : BitVec.ofNat 5 r.toNat = r := by simp
    have hne : r ≠ 31#5 := by intro e; subst e; simp at h
    simp only [h, dite_true, hx, read_gpr_zr, hne, ne_eq, not_false_eq_true, ite_true, hofNat]
  · have hr31 : r = 31#5 := by apply BitVec.eq_of_toNat_eq; simp; omega
    simp [h, read_gpr_zr, hr31]

/-- sail-arm's state after `X_set d 64 v`: `R d` updated unless d = 31. -/
def sailSetX (t : SailState) (r : BitVec 5) (v : BitVec 64) : SailState :=
  if h : r.toNat < 31 then setVal t ⟨r.toNat, h⟩ v else t

/-- The sail-arm side of ADD (shifted register, LSL #0, 64-bit, no flags). -/
theorem sail_add64_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn Rm : BitVec 5) :
    (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
        Rd Rn 0#6 Rm 0#2 0#1 0#1 1#1).run t =
      EStateM.Result.ok () (sailSetX t Rd (read_gpr_zr 64 Rn s + read_gpr_zr 64 Rm s)) := by
  have hn := X_read_rel s t hrel Rn
  have hm := X_read_rel s t hrel Rm
  simp only [decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg]
  have c1 : (0#2 == 3#2) = false := by decide
  have c2 : (1#1 == 0#1 && Sail.BitVec.join1 [Sail.BitVec.access (0#6) 5] == 1#1) = false := by decide
  have c3 : (1#1 == 1#1) = true := by decide
  have c4 : (0#1 == 1#1) = false := by decide
  have hds : DecodeShift 0#2 = pure ShiftType.ShiftType_LSL := rfl
  simp only [c1, c2, c3, c4, hds, Bool.false_eq_true, ite_false, ite_true, pure_bind, BitVec.toNat_ofNat,
    Nat.zero_mod]
  show EStateM.run (do
      let _ ← Armv9.undefined_bitvector 64
      let operand1 ← X_read (↑Rn.toNat) 64
      let operand2 ← ShiftReg (↑Rm.toNat) ShiftType.ShiftType_LSL (↑(0:Nat)) 64
      let _ ← Armv9.undefined_bitvector 4
      let _ ← Armv9.undefined_bitvector 1
      X_set (↑Rd.toNat) 64 (Functions.AddWithCarry operand1 operand2 0#1).fst) t = _
  rw [run_bind_ok _ _ _ _ (undefined_bitvector_run t 64)]
  rw [run_bind_ok _ _ _ _ hn]
  simp only [ShiftReg, bind_assoc]
  rw [run_bind_ok _ _ _ _ hm]
  simp only [pure_bind]
  rw [run_bind_ok _ _ _ _ (undefined_bitvector_run t 4)]
  rw [run_bind_ok _ _ _ _ (undefined_bitvector_run t 1)]
  simp only [Int.natCast_zero, shiftLeft_int_zero, AddWithCarry_fst_zero]
  rw [X_set_run]
  unfold sailSetX
  split <;> rfl

/-- **Pilot: ADD (shifted register, LSL #0, 64-bit) — LNSym ≡ sail-arm.** -/
theorem add64_equiv (Rd Rn Rm : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Add_sub_shifted_reg_cls :=
      { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm, imm6 := 0#6, Rn, Rd }
    let s' := DPR.exec_add_sub_shifted_reg inst s
    ∃ t', (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
              Rd Rn 0#6 Rm 0#2 0#1 0#1 1#1).run t = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_gpr_zr 64 Rd (read_gpr_zr 64 Rn s + read_gpr_zr 64 Rm s)
      (write_pc (read_pc s + 4#64) s) := by
    simp [s', inst, DPR.exec_add_sub_shifted_reg, decode_shift, shift_reg, fst_AddWithCarry_eq_add]
  refine ⟨_, sail_add64_run s t hrel Rd Rn Rm, ?_, ?_, ?_, ?_⟩
  · -- the relation
    constructor
    · intro k
      rw [sailX_eq_regVal, hs']
      generalize read_gpr_zr 64 Rn s + read_gpr_zr 64 Rm s = v
      have hk := hrel.1 k
      rw [sailX_eq_regVal] at hk
      have hpc : ∀ j : BitVec 5, _root_.read_gpr 64 j (write_pc (read_pc s + 4#64) s) =
          _root_.read_gpr 64 j s := by
        intro j; simp only [_root_.read_gpr, write_pc]; rw [r_of_w_different (by simp)]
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
          exact congrArg some (hpc _).symm
      · have hr31 : Rd = 31#5 := by apply BitVec.eq_of_toNat_eq; have := Rd.isLt; simp; omega
        subst hr31
        simp only [show ¬((31#5).toNat < 31) by decide, dite_false, write_gpr_zr, ne_eq,
          not_true_eq_false, ite_false, hk, hpc]
    · rw [hs']
      unfold sailSetX
      have hflag : ∀ f, read_flag f (write_gpr_zr 64 Rd (read_gpr_zr 64 Rn s + read_gpr_zr 64 Rm s)
          (write_pc (read_pc s + 4#64) s)) = read_flag f s := by
        intro f; simp only [write_gpr_zr]; split <;>
          simp [read_flag, _root_.write_gpr, write_pc, r_of_w_different]
      simp only [hflag]
      split
      · unfold sailNZCV; rw [setVal_PSTATE]; exact hrel.2
      · exact hrel.2
  · rw [hs']; simp only [write_gpr_zr]; split <;>
      simp [read_err, _root_.write_gpr, write_pc, r_of_w_different] <;> simpa [read_err] using herr
  · rw [hs']; simp only [write_gpr_zr]; split <;>
      simp [read_pc, _root_.write_gpr, write_pc, r_of_w_different, r_of_w_same]
  · unfold sailSetX; split <;> rfl

/-- `ArmSailRel` is functional in the sail-arm state: LNSym states related to the same `t`
    agree on X0–X30 and NZCV. -/
theorem ArmSailRel_functional {s₁ s₂ : ArmState} {t : SailState}
    (h₁ : ArmSailRel s₁ t) (h₂ : ArmSailRel s₂ t) :
    (∀ k : Fin 31, _root_.read_gpr 64 (BitVec.ofNat 5 k.val) s₁ = _root_.read_gpr 64 (BitVec.ofNat 5 k.val) s₂) ∧
    (read_flag .N s₁, read_flag .Z s₁, read_flag .C s₁, read_flag .V s₁) =
      (read_flag .N s₂, read_flag .Z s₂, read_flag .C s₂, read_flag .V s₂) := by
  refine ⟨fun k => ?_, ?_⟩
  · have := (h₁.1 k).symm.trans (h₂.1 k); exact Option.some.inj this
  · have := h₁.2.symm.trans h₂.2; exact Option.some.inj this

end Equiv

#print axioms Equiv.add64_equiv
#print axioms Equiv.ArmSailRel_functional
