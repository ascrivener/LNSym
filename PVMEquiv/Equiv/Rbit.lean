/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Clz

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem update_getLsbD (x : BitVec 64) (n : Nat) (b : BitVec 1) (k : Nat) (hk : k < 64) :
    (Sail.BitVec.update x n b).getLsbD k = if k = n then b.getLsbD 0 else x.getLsbD k := by
  simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk]
  by_cases h : k = n
  · subst h; simp
  · simp [h]
    by_cases hkn : k < n
    · simp [hkn]
    · have h1 : k - n ≠ 0 := by omega
      have hb : b.getLsbD (k - n) = false := BitVec.getLsbD_of_ge b (k - n) (by omega)
      simp [hkn, h1, hb]


theorem bit_ofBool (b : Bool) : (Bit (Sail.BitVec.join1 [BitVec.ofBool b])).getLsbD 0 = b := by
  cases b <;> decide

theorem bit_join1_access (x : BitVec 64) (j : Nat) (hj : j < 64) :
    (Bit (Sail.BitVec.join1 [Sail.BitVec.access x j])).getLsbD 0 = x.getLsbD j := by
  have hx : x[j]! = x.getLsbD j := by
    rw [getElem!_pos x j hj, BitVec.getLsbD_eq_getElem hj]
  show (Bit (Sail.BitVec.join1 [BitVec.ofBool x[j]!])).getLsbD 0 = _
  rw [hx, bit_ofBool]

/-- The upward range `[0, …, 63]` of sail-arm's RBIT loop. -/
def upRange : IntRange := { stop := 63, step_pos := by decide }

theorem loop_congr' {β : Type} (R : IntRange) (f : (i : Int) → i ∈ R → β → SailM (ForInStep β)) (b : β)
    {i j : Int} (h : i = j) (hs : (i - R.start) % R.step = 0) :
    IntRange.forIn'.loop R f b i hs = IntRange.forIn'.loop R f b j (h ▸ hs) := by
  subst h; rfl

theorem loop_rbit (op : BitVec 64) (R : IntRange) (hst : R.start = 0) (hsp : R.stop = 63) (hstep : R.step = 1)
    (f : (i : Int) → i ∈ R → BitVec 64 → SailM (ForInStep (BitVec 64)))
    (hf : ∀ i h r, f i h r =
      pure (ForInStep.yield (Sail.BitVec.update r (63 - i).toNat (Bit (Sail.BitVec.join1 [Sail.BitVec.access op i.toNat]))))) :
    ∀ m n : Nat, n + m = 64 → ∀ (r : BitVec 64) hs (t : SailState), ∃ r',
      (IntRange.forIn'.loop R f r (n : Int) hs).run t = EStateM.Result.ok r' t ∧
      ∀ k < 64, r'.getLsbD k = if n ≤ 63 - k then op.getLsbD (63 - k) else r.getLsbD k := by
  intro m
  induction m with
  | zero =>
    intro n hn r hs t
    refine ⟨r, ?_, fun k hk => ?_⟩
    · rw [IntRange.forIn'.loop.eq_1]
      have hnot : ¬ ((n : Nat) : Int) ∈ R := by simp [Membership.mem, hst, hsp, hstep]; omega
      simp only [hnot, dite_false]; rfl
    · have : ¬ n ≤ 63 - k := by omega
      simp [this]
  | succ m ih =>
    intro n hn r hs t
    rw [IntRange.forIn'.loop.eq_1]
    have hmem : ((n : Nat) : Int) ∈ R := by simp [Membership.mem, hst, hsp, hstep]; omega
    simp only [hmem, dite_true, hf, pure_bind]
    have heq : ((n : Nat) : Int) + R.step = ((n + 1 : Nat) : Int) := by simp [hstep]
    rw [loop_congr' _ _ _ heq]
    obtain ⟨r', hrun, hbits⟩ := ih (n + 1) (by omega) _ _ t
    refine ⟨r', hrun, fun k hk => ?_⟩
    rw [hbits k hk]
    have h63 : (63 - ((n : Nat) : Int)).toNat = 63 - n := by omega
    have hn' : ((n : Nat) : Int).toNat = n := by simp
    simp only [h63, hn']
    rw [update_getLsbD _ _ _ _ hk, bit_join1_access _ _ (by omega)]
    by_cases h1 : n + 1 ≤ 63 - k
    · have : n ≤ 63 - k := by omega
      have hk' : k ≠ 63 - n := by omega
      simp [h1, this]
    · by_cases h2 : n ≤ 63 - k
      · have hk' : k = 63 - n := by omega
        subst hk'
        have e : 63 - (63 - n) = n := by omega
        simp [e]
      · have hk' : k ≠ 63 - n := by omega
        simp [h1, h2, hk']

theorem sail_rbit64_run (s : ArmState) (t : SailState) (hrel : ArmSailRel s t) (Rd Rn : BitVec 5) :
    (decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit Rd Rn 1#1).run t =
      EStateM.Result.ok () (sailSetX t Rd (read_gpr_zr 64 Rn s).reverse) := by
  have hn := X_read_rel s t hrel Rn
  simp only [decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit,
    execute_aarch64_instrs_integer_arithmetic_rbit, forIn, ForIn.forIn, forIn', ForIn'.forIn', IntRange.forIn']
  generalize hds : (if (1#1 == 1#1) = true then 64 else 32) = ds
  have h64 : ds = 64 := by rw [← hds]; decide
  subst h64
  rw [run_bind_ok _ _ _ _ hn, run_bind_ok _ _ _ _ (undefined_bitvector_run t 64)]
  simp only [bind_pure]
  obtain ⟨r', hrun, hbits⟩ := loop_rbit (read_gpr_zr 64 Rn s) { stop := ↑(64:Nat) - 1, step_pos := by decide }
    rfl (by decide) rfl
    (fun a x r => do
      pure PUnit.unit
      pure (ForInStep.yield (Sail.BitVec.update r (↑(64:Nat) - 1 - a).toNat
        (Bit (Sail.BitVec.join1 [Sail.BitVec.access (read_gpr_zr 64 Rn s) a.toNat])))))
    (fun i h r => by
      have : (↑(64:Nat) - 1 - i : Int) = 63 - i := by omega
      simp only [this, pure_bind]) 64 0 (by omega) _ (by decide) t
  erw [run_bind_ok _ _ _ _ hrun]
  have hrev : r' = (read_gpr_zr 64 Rn s).reverse := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [hbits k hk, BitVec.getLsbD_reverse]
    simp [BitVec.getMsbD, hk]
  rw [hrev, X_set_run]
  unfold sailSetX
  split <;> rfl

/-- **RBIT (64-bit): LNSym ≡ sail-arm.** -/
theorem rbit64_equiv (Rd Rn : BitVec 5) (s : ArmState) (t : SailState)
    (herr : read_err s = StateError.None) (hrel : ArmSailRel s t) :
    let inst : Data_processing_one_source_cls :=
      { sf := 1#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000000#6, Rn, Rd }
    let s' := DPR.exec_data_processing_one_source inst s
    ∃ t', (decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit Rd Rn 1#1).run t
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc s + 4#64
        ∧ t'.mem = t.mem := by
  intro inst s'
  have hs' : s' = write_pc (read_pc s + 4#64) (write_gpr_zr 64 Rd (read_gpr_zr 64 Rn s).reverse s) := by
    simp only [s', inst, DPR.exec_data_processing_one_source, DPR.exec_data_processing_rbit]
    simp [pc_gpr]
  refine ⟨_, sail_rbit64_run s t hrel Rd Rn, ?_, ?_, ?_, ?_⟩
  · rw [hs']; exact rel_write s t hrel Rd _ _
  · rw [hs']; exact err_write s herr Rd _ _
  · rw [hs']; exact pc_write s Rd _ _
  · unfold sailSetX; split <;> rfl

theorem rbit64_equiv_default (Rd Rn : BitVec 5) :
    let inst : Data_processing_one_source_cls :=
      { sf := 1#1, S := 0#1, opcode2 := 0b00000#5, opcode := 0b000000#6, Rn, Rd }
    let s' := DPR.exec_data_processing_one_source inst ArmState.default
    ∃ t', (decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit Rd Rn 1#1).run t₀
              = EStateM.Result.ok () t'
        ∧ ArmSailRel s' t'
        ∧ read_err s' = StateError.None ∧ read_pc s' = read_pc ArmState.default + 4#64
        ∧ t'.mem = t₀.mem :=
  rbit64_equiv Rd Rn ArmState.default t₀ (by simp [read_err, r, ArmState.default, read_base_error])
    rel_default_t₀

#print axioms rbit64_equiv
#print axioms rbit64_equiv_default

end Equiv
