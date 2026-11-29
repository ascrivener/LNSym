/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Umulh

open Armv9 Armv9.Functions

namespace Equiv

/-- Downward search for a set bit among bits `n-1, …, 0`. -/
def search {w : Nat} (x : BitVec w) : Nat → Option Nat
  | 0 => none
  | n + 1 => if x.getLsbD n then some n else search x n

/-- The downward range `[w-1, …, 0]` with step -1 that sail-arm's `HighestSetBit` iterates. -/
def downRange (w : Nat) : IntRange := { start := (w : Int) - 1, stop := 0, step := -1, step_pos := by decide }

theorem loop_congr {β : Type} (R : IntRange) (f : (i : Int) → i ∈ R → β → ExceptM Int (ForInStep β)) (b : β)
    {i j : Int} (h : i = j) (hs : (i - R.start) % R.step = 0) :
    IntRange.forIn'.loop R f b i hs = IntRange.forIn'.loop R f b j (h ▸ hs) := by
  subst h; rfl

theorem loop_search {w : Nat} (x : BitVec w)
    (f : (i : Int) → i ∈ downRange w → Unit → ExceptM Int (ForInStep Unit))
    (hf : ∀ i h, f i h () = if x.getLsbD i.toNat then throw i else pure (ForInStep.yield ())) :
    ∀ n : Nat, n ≤ w → ∀ hs,
      IntRange.forIn'.loop (downRange w) f () ((n : Int) - 1) hs =
        match search x n with
        | some j => throw (j : Int)
        | none => pure () := by
  intro n
  induction n with
  | zero =>
    intro _ hs
    rw [IntRange.forIn'.loop.eq_1]
    have hnot : ¬ (-1 : Int) ∈ downRange w := by
      simp [Membership.mem, downRange]
    simp [hnot, search]
  | succ n ih =>
    intro hn hs
    rw [IntRange.forIn'.loop.eq_1]
    have hmem : (((n + 1 : Nat) : Int) - 1) ∈ downRange w := by
      simp [Membership.mem, downRange]; omega
    simp only [hmem, dite_true, hf]
    have hi : ((((n + 1 : Nat) : Int) - 1).toNat) = n := by omega
    simp only [hi, search]
    by_cases hb : x.getLsbD n
    · simp [hb]
    · simp [hb]
      have heq : ((n : Nat) : Int) + (downRange w).step = (n : Int) - 1 := by simp [downRange]; omega
      rw [loop_congr _ _ _ heq]
      exact ih (by omega) _

theorem join1_access_eq {w : Nat} (x : BitVec w) (n : Nat) (hn : n < w) :
    (Sail.BitVec.join1 [Sail.BitVec.access x n] == 1#1) = x.getLsbD n := by
  have hx : x[n]! = x.getLsbD n := by
    rw [getElem!_pos x n hn, BitVec.getLsbD_eq_getElem hn]
  simp only [Sail.BitVec.join1, Sail.BitVec.access]
  rw [hx]
  cases x.getLsbD n <;> rfl

/-- sail-arm's `HighestSetBit` (64-bit) as a search result. -/
theorem HighestSetBit_eq (x : BitVec 64) :
    HighestSetBit x = match search x 64 with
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
      have hi : i.toNat < 64 := by simp [Membership.mem, downRange] at h; omega
      simp only [join1_access_eq x _ hi]
      split
      · show (throw i >>= fun y => pure (ForInStep.yield y) : ExceptM Int _) = throw i
        rfl
      · rfl)
    64 (Nat.le_refl _)
  erw [key]
  cases hsr : search x 64 <;> rfl

theorem search_none {w : Nat} (x : BitVec w) : ∀ n, search x n = none → ∀ i < n, x.getLsbD i = false := by
  intro n; induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [search] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hb
      by_cases hin : i = n
      · subst hin; simpa using hb
      · exact ih h i (by omega)

theorem search_some {w : Nat} (x : BitVec w) : ∀ n j, search x n = some j →
    j < n ∧ x.getLsbD j = true ∧ ∀ i, j < i → i < n → x.getLsbD i = false := by
  intro n; induction n with
  | zero => intro j h; simp [search] at h
  | succ n ih =>
    intro j h
    simp only [search] at h
    split at h
    · rename_i hb
      simp at h; subst h
      exact ⟨by omega, hb, fun i h1 h2 => by omega⟩
    · rename_i hb
      obtain ⟨h1, h2, h3⟩ := ih j h
      refine ⟨by omega, h2, fun i hi1 hi2 => ?_⟩
      by_cases hin : i = n
      · subst hin; simpa using hb
      · exact h3 i hi1 (by omega)

theorem search_clz (x : BitVec 64) :
    search x 64 = if x = 0#64 then none else some (63 - x.clz.toNat) := by
  by_cases hx : x = 0#64
  · subst hx; simp only [ite_true]
    cases h : search (0#64) 64 with
    | none => rfl
    | some j => have := (search_some _ 64 j h).2.1; simp at this
  · simp only [hx, ite_false]
    have hset := BitVec.getLsbD_true_clz_of_ne_zero (x := x) (by decide) hx
    have hc := BitVec.clz_le (x := x)
    have hcn : x.clz.toNat ≤ 64 := by simpa [BitVec.le_def] using hc
    have hlt := BitVec.toNat_lt_two_pow_sub_clz (x := x)
    cases h : search x 64 with
    | none =>
      have := search_none x 64 h (64 - 1 - x.clz.toNat) (by omega)
      rw [hset] at this; exact absurd this (by simp)
    | some j =>
      obtain ⟨hj, hjb, habove⟩ := search_some x 64 j h
      congr 1
      rcases Nat.lt_trichotomy j (63 - x.clz.toNat) with hlt' | heq | hgt
      · -- j below the clz bit: the clz bit would have to be clear
        have := habove (64 - 1 - x.clz.toNat) (by omega) (by omega)
        rw [hset] at this; exact absurd this (by simp)
      · exact heq
      · -- j above the clz bit: x would be ≥ 2^j
        have hjt : x.toNat.testBit j = true := by
          simpa [BitVec.getLsbD] using hjb
        have := Nat.ge_two_pow_of_testBit hjt
        have : 2 ^ (64 - x.clz.toNat) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        omega

end Equiv
