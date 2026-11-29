/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Msub

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv


/-- sail-arm's EXTR result (64-bit) is LNSym's `extractLsb'` of the concatenation. -/
theorem extr_bits (a b : BitVec 64) (imms : BitVec 6) :
    BitVec.setWidth 64 (Sail.BitVec.extractLsb (BitVec.setWidth (2 * 64) (a ++ b))
        (((imms.toNat : Int) + (64 : Nat)) - 1).toNat imms.toNat)
      = (a ++ b).extractLsb' imms.toNat 64 := by
  have hi := imms.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have e : (((imms.toNat : Int) + (64 : Nat)) - 1).toNat = imms.toNat + 63 := by omega
  rw [e]
  simp [hi']
  omega

theorem sail_extr64_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn Rm : BitVec 5)
    (imms : BitVec 6) :
    (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm 1#1 1#1).run t =
      EStateM.Result.ok ()
        (sailSetX t Rd ((read_gpr_zr 64 Rn s ++ read_gpr_zr 64 Rm s).extractLsb' imms.toNat 64)) := by
  have hn := X_read_rel s t hrel Rn
  have hm := X_read_rel s t hrel Rm
  show EStateM.run (do
      let operand1 ← X_read (↑Rn.toNat) 64
      let operand2 ← X_read (↑Rm.toNat) 64
      Armv9.sail_assert ((((imms.toNat : Int) + ((64 : Nat) : Int)) - 1) <b (2 * ((64 : Nat) : Int)))
        "src/instrs64.sail:10732.59-10732.60"
      X_set (↑Rd.toNat) 64 (BitVec.setWidth 64 (Sail.BitVec.extractLsb
        (BitVec.setWidth (2 * 64) (operand1 ++ operand2))
        ((((imms.toNat : Int) + ((64 : Nat) : Int)) - 1).toNat) imms.toNat))) t = _
  rw [run_bind_ok _ _ _ _ hn, run_bind_ok _ _ _ _ hm]
  have hb : ((((imms.toNat : Int) + ((64 : Nat) : Int)) - 1) <b (2 * ((64 : Nat) : Int))) = true := by
    have := imms.isLt; simp; omega
  simp only [Armv9.sail_assert, PreSail.sail_assert, hb, ite_true]
  rw [extr_bits]
  show (X_set (↑Rd.toNat) 64 _).run t = _
  rw [X_set_run]
  unfold sailSetX
  split <;> rfl

/-- LNSym's EXTR (64-bit) writes `(Rn ++ Rm)<imms + 63 : imms>` to `Rd` and advances the PC. -/
theorem exec_extr64 (Rd Rn Rm : BitVec 5) (imms : BitVec 6) (s : ArmState) :
    DPI.exec_extract { sf := 1#1, op21 := 0#2, N := 1#1, o0 := 0#1, Rm, imms, Rn, Rd } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 64 Rd ((read_gpr_zr 64 Rn s ++ read_gpr_zr 64 Rm s).extractLsb' imms.toNat 64) s) := by
  have h : DPI.exec_extract { sf := 1#1, op21 := 0#2, N := 1#1, o0 := 0#1, Rm, imms, Rn, Rd } s
      = write_pc (read_pc (write_gpr_zr 64 Rd
            ((read_gpr_zr 64 Rn s ++ read_gpr_zr 64 Rm s).extractLsb' imms.toNat 64) s) + 4#64)
          (write_gpr_zr 64 Rd ((read_gpr_zr 64 Rn s ++ read_gpr_zr 64 Rm s).extractLsb' imms.toNat 64) s) := by
    unfold DPI.exec_extract
    simp only [ne_eq, not_true_eq_false, false_or, BitVec.reduceEq]
    rfl
  rw [h, pc_gpr]

/-- **EXTR (64-bit): LNSym ≡ sail-arm.** -/
theorem extr64_equiv (Rd Rn Rm : BitVec 5) (imms : BitVec 6) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Extract_cls := { sf := 1#1, op21 := 0#2, N := 1#1, o0 := 0#1, Rm, imms, Rn, Rd }
    let s' := DPI.exec_extract inst s
    ∃ t', (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm 1#1 1#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = _ := exec_extr64 Rd Rn Rm imms s
  refine ⟨_, sail_extr64_run s t hrel Rd Rn Rm imms, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem extr64_equiv_default (Rd Rn Rm : BitVec 5) (imms : BitVec 6) :
    let inst : Extract_cls := { sf := 1#1, op21 := 0#2, N := 1#1, o0 := 0#1, Rm, imms, Rn, Rd }
    let s' := DPI.exec_extract inst ArmState.default
    ∃ t', (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm 1#1 1#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  extr64_equiv Rd Rn Rm imms ArmState.default t₀
    (by simp [read_err, r, ArmState.default, read_base_error]) rel_default_t₀

#print axioms extr64_equiv
#print axioms extr64_equiv_default

end Equiv
