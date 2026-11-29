/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Rel

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

theorem undefined_bitvector_run (t : SailState) (n : Nat) :
    (Armv9.undefined_bitvector n).run t =
      EStateM.Result.ok (trivialChoiceSource.choose (.bitvector n) ()) t := by
  rfl

theorem extractLsb_63_0 (x : BitVec 64) : Sail.BitVec.extractLsb x 63 0 = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp [Sail.BitVec.extractLsb]
  exact BitVec.getLsbD_eq_getElem (by omega)

theorem X_read_run (t : SailState) (r : BitVec 5) :
    (X_read (↑r.toNat) 64).run t =
      if h : r.toNat < 31 then
        match regVal t ⟨r.toNat, h⟩ with
        | some v => EStateM.Result.ok v t
        | none => EStateM.Result.error Sail.Error.Unreachable t
      else EStateM.Result.ok 0#64 t := by
  have hr := r.isLt
  simp only [X_read, Armv9.sail_assert, PreSail.sail_assert]
  by_cases h : r.toNat < 31
  · have hne : ((↑r.toNat : Int) != 31) = true := by simp; omega
    simp only [h, dite_true]
    have := get_R_run t ⟨r.toNat, h⟩
    have hb : ((↑r.toNat ≥b (0:Int)) && (↑r.toNat : Int) ≤b 31) = true := by
      simp; omega
    simp only [Int.toNat_natCast] at this ⊢
    simp only [EStateM.run] at this ⊢
    have hw : (64 == 8 || (64 == 16 || (64 == 32 || 64 == 64))) = true := by decide
    simp only [hb, hw, hne, ite_true, bind, EStateM.bind, pure, EStateM.pure]
    rw [this]
    rcases regVal t ⟨r.toNat, h⟩ with _ | v <;> simp [extractLsb_63_0]
  · have hr31 : r.toNat = 31 := by omega
    have hw : (64 == 8 || (64 == 16 || (64 == 32 || 64 == 64))) = true := by decide
    simp only [h, dite_false, hr31, hw, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    rfl

end Equiv
#print axioms Equiv.X_read_run
