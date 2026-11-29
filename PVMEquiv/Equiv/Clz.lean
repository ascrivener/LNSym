/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Loop

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem CountLeadingZeroBits_eq (x : BitVec 64) :
    CountLeadingZeroBits x = (x.clz.toNat : Int) := by
  unfold CountLeadingZeroBits
  rw [HighestSetBit_eq, search_clz]
  have hc : x.clz.toNat ≤ 64 := by simpa [BitVec.le_def] using BitVec.clz_le (x := x)
  by_cases hx : x = 0#64
  · subst hx
    have : (0#64).clz.toNat = 64 := by decide
    simp [this, Sail.BitVec.length]
  · have hc' : x.clz.toNat < 64 := by
      have h2 : x.clz ≠ ↑(64:Nat) := fun e => hx ((BitVec.clz_eq_iff_eq_zero).mp e)
      have : x.clz.toNat ≠ 64 := fun e => h2 (BitVec.eq_of_toNat_eq (by simp [e]))
      omega
    simp only [hx, ite_false, Sail.BitVec.length]
    have : ((63 - x.clz.toNat : Nat) : Int) = 63 - (x.clz.toNat : Int) := by
      rw [Int.ofNat_sub (by omega)]; rfl
    rw [this]; omega

theorem subrange_natCast (c : Nat) (hc : c < 2 ^ 64) :
    BitVec.setWidth 64 (integer_subrange (↑c : Int) ((↑(64:Nat) : Int) - 1) 0) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp [integer_subrange, Sail.get_slice_int]

theorem sail_clz64_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn : BitVec 5) :
    (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn 0#1 1#1).run t =
      EStateM.Result.ok () (sailSetX t Rd (read_gpr_zr 64 Rn s).clz) := by
  have hn := X_read_rel s t hrel Rn
  show EStateM.run (do
      let _ ← Armv9.undefined_int ()
      let operand1 ← X_read (↑Rn.toNat) 64
      X_set (↑Rd.toNat) 64 (BitVec.setWidth 64 (integer_subrange
        (if (CountOp.CountOp_CLZ == CountOp.CountOp_CLZ) = true then CountLeadingZeroBits operand1
         else CountLeadingSignBits operand1) ((↑(64:Nat) : Int) - 1) 0))) t = _
  rw [run_bind_ok _ _ _ _ (undefined_int_run t), run_bind_ok _ _ _ _ hn]
  have hc : (CountOp.CountOp_CLZ == CountOp.CountOp_CLZ) = true := rfl
  simp only [hc, ite_true, CountLeadingZeroBits_eq]
  have hlt : (read_gpr_zr 64 Rn s).clz.toNat < 2 ^ 64 := BitVec.isLt _
  rw [subrange_natCast _ hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq, X_set_run]
  unfold sailSetX
  split <;> rfl

/-- **CLZ (64-bit): LNSym ≡ sail-arm.** -/
theorem clz64_equiv (Rd Rn : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Data_processing_one_source_cls :=
      { sf := 1#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000100#6, Rn, Rd }
    let s' := DPR.exec_data_processing_one_source inst s
    ∃ t', (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn 0#1 1#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_pc (read_pc s + 4#64) (write_gpr_zr 64 Rd (read_gpr_zr 64 Rn s).clz s) := by
    simp only [s', inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_clz]
    simp [pc_gpr]
  refine ⟨_, sail_clz64_run s t hrel Rd Rn, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem clz64_equiv_default (Rd Rn : BitVec 5) :
    let inst : Data_processing_one_source_cls :=
      { sf := 1#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000100#6, Rn, Rd }
    let s' := DPR.exec_data_processing_one_source inst ArmState.default
    ∃ t', (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn 0#1 1#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  clz64_equiv Rd Rn ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

#print axioms clz64_equiv
#print axioms clz64_equiv_default

end Equiv
