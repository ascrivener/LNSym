/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Extr
import Equiv.W32

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem extr32_bits (a b : BitVec 32) (imms : BitVec 6) (himms : imms.toNat < 32) :
    BitVec.setWidth 32 (Sail.BitVec.extractLsb (BitVec.setWidth (2 * 32) (a ++ b))
        (((imms.toNat : Int) + (32 : Nat)) - 1).toNat imms.toNat)
      = (a ++ b).extractLsb' imms.toNat 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have e : (((imms.toNat : Int) + (32 : Nat)) - 1).toNat = imms.toNat + 31 := by omega
  rw [e]
  simp [hi']
  omega

theorem sail_extr32_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn Rm : BitVec 5)
    (imms : BitVec 6) (himms : imms.toNat < 32) :
    (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm 0#1 0#1).run t =
      EStateM.Result.ok ()
        (sailSetX t Rd (((read_gpr_zr 32 Rn s ++ read_gpr_zr 32 Rm s).extractLsb' imms.toNat 32).setWidth 64)) := by
  have hn := X_read32_rel s t hrel Rn
  have hm := X_read32_rel s t hrel Rm
  have h5all : ∀ x : BitVec 6, x.toNat < 32 →
      ((0#1 == 0#1) && (Sail.BitVec.join1 [Sail.BitVec.access x 5] == 1#1)) = false := by decide
  have h5 := h5all imms himms
  have hne : ((0#1 : BitVec 1) != 0#1) = false := by decide
  simp only [decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate, h5, hne,
    Bool.false_eq_true, ite_false]
  show EStateM.run (do
      let operand1 ← X_read (↑Rn.toNat) 32
      let operand2 ← X_read (↑Rm.toNat) 32
      Armv9.sail_assert ((((imms.toNat : Int) + ((32 : Nat) : Int)) - 1) <b (2 * ((32 : Nat) : Int)))
        "src/instrs64.sail:10732.59-10732.60"
      X_set (↑Rd.toNat) 32 (BitVec.setWidth 32 (Sail.BitVec.extractLsb
        (BitVec.setWidth (2 * 32) (operand1 ++ operand2))
        ((((imms.toNat : Int) + ((32 : Nat) : Int)) - 1).toNat) imms.toNat))) t = _
  rw [run_bind_ok _ _ _ _ hn, run_bind_ok _ _ _ _ hm]
  have hb : ((((imms.toNat : Int) + ((32 : Nat) : Int)) - 1) <b (2 * ((32 : Nat) : Int))) = true := by
    simp; omega
  simp only [Armv9.sail_assert, PreSail.sail_assert, hb, ite_true]
  rw [extr32_bits _ _ _ himms]
  show (X_set (↑Rd.toNat) 32 _).run t = _
  rw [X_set32_run]

theorem exec_extr32 (Rd Rn Rm : BitVec 5) (imms : BitVec 6) (himms : imms.toNat < 32) (s : ArmState) :
    DPI.exec_extract { sf := 0#1, op21 := 0#2, N := 0#1, o0 := 0#1, Rm, imms, Rn, Rd } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 64 Rd
            (((read_gpr_zr 32 Rn s ++ read_gpr_zr 32 Rm s).extractLsb' imms.toNat 32).setWidth 64) s) := by
  have hall : ∀ x : BitVec 6, x.toNat < 32 → BitVec.lsb x 5 = 0#1 := by decide
  have h5 := hall imms himms
  have h : DPI.exec_extract { sf := 0#1, op21 := 0#2, N := 0#1, o0 := 0#1, Rm, imms, Rn, Rd } s
      = write_pc (read_pc (write_gpr_zr 32 Rd
            ((read_gpr_zr 32 Rn s ++ read_gpr_zr 32 Rm s).extractLsb' imms.toNat 32) s) + 4#64)
          (write_gpr_zr 32 Rd ((read_gpr_zr 32 Rn s ++ read_gpr_zr 32 Rm s).extractLsb' imms.toNat 32) s) := by
    unfold DPI.exec_extract
    simp only [ne_eq, not_true_eq_false, false_or, BitVec.reduceEq, h5, and_false, or_false,
      ite_false, true_and]
    rfl
  rw [h, write_gpr_zr32, pc_gpr]

/-- **EXTR (32-bit): LNSym ≡ sail-arm**, for the valid 32-bit encodings (`imms < 32`; both models
    reject `imms ≥ 32`). `Xd` ends up holding the zero-extended 32-bit result on both sides. -/
theorem extr32_equiv (Rd Rn Rm : BitVec 5) (imms : BitVec 6) (himms : imms.toNat < 32)
    (s : ArmState) (t : SailState) (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Extract_cls := { sf := 0#1, op21 := 0#2, N := 0#1, o0 := 0#1, Rm, imms, Rn, Rd }
    let s' := DPI.exec_extract inst s
    ∃ t', (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm 0#1 0#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = _ := exec_extr32 Rd Rn Rm imms himms s
  refine ⟨_, sail_extr32_run s t hrel Rd Rn Rm imms himms, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem extr32_equiv_default (Rd Rn Rm : BitVec 5) :
    let inst : Extract_cls := { sf := 0#1, op21 := 0#2, N := 0#1, o0 := 0#1, Rm, imms := 5#6, Rn, Rd }
    let s' := DPI.exec_extract inst ArmState.default
    ∃ t', (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn 5#6 Rm 0#1 0#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  extr32_equiv Rd Rn Rm 5#6 (by decide) ArmState.default t₀
    (by simp [read_err, r, ArmState.default, read_base_error]) rel_default_t₀

#print axioms extr32_equiv
#print axioms extr32_equiv_default

end Equiv
