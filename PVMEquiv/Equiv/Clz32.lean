/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Clz
import Equiv.W32

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

/-- sail-arm's `HighestSetBit` (32-bit) as a search result. -/
theorem HighestSetBit32_eq (x : BitVec 32) :
    HighestSetBit x = match search x 32 with
      | some j => (j : Int)
      | none => -1 := by
  unfold HighestSetBit
  simp only [forIn, ForIn.forIn, forIn', ForIn'.forIn', IntRange.forIn']
  have key := loop_search x
    (fun a _ r => if (Sail.BitVec.join1 [Sail.BitVec.access x a.toNat] == 1#1) = true then do
                  let y ← throw a
                  pure PUnit.unit
                  pure (ForInStep.yield y)
                else do
                  let y ← pure ()
                  pure PUnit.unit
                  pure (ForInStep.yield y))
    (by
      intro i h
      have hi : i.toNat < 32 := by simp [Membership.mem, downRange] at h; omega
      simp only [join1_access_eq x _ hi]
      split
      · show (throw i >>= fun y => pure (ForInStep.yield y) : ExceptM Int _) = throw i
        rfl
      · rfl)
    32 (Nat.le_refl _)
  erw [key]
  cases hsr : search x 32 <;> rfl

theorem search_clz32 (x : BitVec 32) :
    search x 32 = if x = 0#32 then none else some (31 - x.clz.toNat) := by
  by_cases hx : x = 0#32
  · subst hx; simp only [ite_true]
    cases h : search (0#32) 32 with
    | none => rfl
    | some j => have := (search_some _ 32 j h).2.1; simp at this
  · simp only [hx, ite_false]
    have hset := BitVec.getLsbD_true_clz_of_ne_zero (x := x) (by decide) hx
    have hc := BitVec.clz_le (x := x)
    have hcn : x.clz.toNat ≤ 32 := by simpa [BitVec.le_def] using hc
    have hlt := BitVec.toNat_lt_two_pow_sub_clz (x := x)
    cases h : search x 32 with
    | none =>
      have := search_none x 32 h (32 - 1 - x.clz.toNat) (by omega)
      rw [hset] at this; exact absurd this (by simp)
    | some j =>
      obtain ⟨hj, hjb, habove⟩ := search_some x 32 j h
      congr 1
      rcases Nat.lt_trichotomy j (31 - x.clz.toNat) with hlt' | heq | hgt
      · -- j below the clz bit: the clz bit would have to be clear
        have := habove (32 - 1 - x.clz.toNat) (by omega) (by omega)
        rw [hset] at this; exact absurd this (by simp)
      · exact heq
      · -- j above the clz bit: x would be ≥ 2^j
        have hjt : x.toNat.testBit j = true := by
          simpa [BitVec.getLsbD] using hjb
        have := Nat.ge_two_pow_of_testBit hjt
        have : 2 ^ (32 - x.clz.toNat) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        omega

theorem CountLeadingZeroBits32_eq (x : BitVec 32) :
    CountLeadingZeroBits x = (x.clz.toNat : Int) := by
  unfold CountLeadingZeroBits
  rw [HighestSetBit32_eq, search_clz32]
  have hc : x.clz.toNat ≤ 32 := by simpa [BitVec.le_def] using BitVec.clz_le (x := x)
  by_cases hx : x = 0#32
  · subst hx
    have : (0#32).clz.toNat = 32 := by decide
    simp [this, Sail.BitVec.length]
  · have hc' : x.clz.toNat < 32 := by
      have h2 : x.clz ≠ ↑(32:Nat) := fun e => hx ((BitVec.clz_eq_iff_eq_zero).mp e)
      have : x.clz.toNat ≠ 32 := fun e => h2 (BitVec.eq_of_toNat_eq (by simp [e]))
      omega
    simp only [hx, ite_false, Sail.BitVec.length]
    have : ((31 - x.clz.toNat : Nat) : Int) = 31 - (x.clz.toNat : Int) := by
      rw [Int.ofNat_sub (by omega)]; rfl
    rw [this]; omega

theorem subrange_natCast32 (c : Nat) (hc : c < 2 ^ 32) :
    BitVec.setWidth 32 (integer_subrange (↑c : Int) ((↑(32:Nat) : Int) - 1) 0) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp [integer_subrange, Sail.get_slice_int]

theorem sail_clz32_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn : BitVec 5) :
    (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn 0#1 0#1).run t =
      EStateM.Result.ok () (sailSetX t Rd ((read_gpr_zr 32 Rn s).clz.setWidth 64)) := by
  have hn := X_read32_rel s t hrel Rn
  show EStateM.run (do
      let _ ← Armv9.undefined_int ()
      let operand1 ← X_read (↑Rn.toNat) 32
      X_set (↑Rd.toNat) 32 (BitVec.setWidth 32 (integer_subrange
        (if (CountOp.CountOp_CLZ == CountOp.CountOp_CLZ) = true then CountLeadingZeroBits operand1
         else CountLeadingSignBits operand1) ((↑(32:Nat) : Int) - 1) 0))) t = _
  rw [run_bind_ok _ _ _ _ (undefined_int_run t), run_bind_ok _ _ _ _ hn]
  have hc : (CountOp.CountOp_CLZ == CountOp.CountOp_CLZ) = true := rfl
  simp only [hc, ite_true, CountLeadingZeroBits32_eq]
  have hlt : (read_gpr_zr 32 Rn s).clz.toNat < 2 ^ 32 := BitVec.isLt _
  rw [subrange_natCast32 _ hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq, X_set32_run]

/-- **CLZ (32-bit): LNSym ≡ sail-arm.** `Xd` ends up holding the zero-extended 32-bit count. -/
theorem clz32_equiv (Rd Rn : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Data_processing_one_source_cls :=
      { sf := 0#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000100#6, Rn, Rd }
    let s' := DPR.exec_data_processing_one_source inst s
    ∃ t', (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn 0#1 0#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_pc (read_pc s + 4#64)
      (write_gpr_zr 64 Rd ((read_gpr_zr 32 Rn s).clz.setWidth 64) s) := by
    rw [← write_gpr_zr32]
    simp only [s', inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_clz]
    simp
    rw [write_gpr_zr32, pc_gpr]
  refine ⟨_, sail_clz32_run s t hrel Rd Rn, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem clz32_equiv_default (Rd Rn : BitVec 5) :
    let inst : Data_processing_one_source_cls :=
      { sf := 0#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000100#6, Rn, Rd }
    let s' := DPR.exec_data_processing_one_source inst ArmState.default
    ∃ t', (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn 0#1 0#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  clz32_equiv Rd Rn ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

#print axioms clz32_equiv
#print axioms clz32_equiv_default

end Equiv
