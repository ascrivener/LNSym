/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Rel

open Armv9 Armv9.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

namespace Equiv

/-- Left inverse of `gprReg`. -/
def gprIdx : Register → Option (Fin 31)
  | Register.R0 => some ⟨0, by decide⟩
  | Register.R1 => some ⟨1, by decide⟩
  | Register.R2 => some ⟨2, by decide⟩
  | Register.R3 => some ⟨3, by decide⟩
  | Register.R4 => some ⟨4, by decide⟩
  | Register.R5 => some ⟨5, by decide⟩
  | Register.R6 => some ⟨6, by decide⟩
  | Register.R7 => some ⟨7, by decide⟩
  | Register.R8 => some ⟨8, by decide⟩
  | Register.R9 => some ⟨9, by decide⟩
  | Register.R10 => some ⟨10, by decide⟩
  | Register.R11 => some ⟨11, by decide⟩
  | Register.R12 => some ⟨12, by decide⟩
  | Register.R13 => some ⟨13, by decide⟩
  | Register.R14 => some ⟨14, by decide⟩
  | Register.R15 => some ⟨15, by decide⟩
  | Register.R16 => some ⟨16, by decide⟩
  | Register.R17 => some ⟨17, by decide⟩
  | Register.R18 => some ⟨18, by decide⟩
  | Register.R19 => some ⟨19, by decide⟩
  | Register.R20 => some ⟨20, by decide⟩
  | Register.R21 => some ⟨21, by decide⟩
  | Register.R22 => some ⟨22, by decide⟩
  | Register.R23 => some ⟨23, by decide⟩
  | Register.R24 => some ⟨24, by decide⟩
  | Register.R25 => some ⟨25, by decide⟩
  | Register.R26 => some ⟨26, by decide⟩
  | Register.R27 => some ⟨27, by decide⟩
  | Register.R28 => some ⟨28, by decide⟩
  | Register.R29 => some ⟨29, by decide⟩
  | Register.R30 => some ⟨30, by decide⟩
  | _ => none

theorem gprIdx_gprReg : ∀ k : Fin 31, gprIdx (gprReg k) = some k
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => rfl
  | ⟨20, _⟩ => rfl
  | ⟨21, _⟩ => rfl
  | ⟨22, _⟩ => rfl
  | ⟨23, _⟩ => rfl
  | ⟨24, _⟩ => rfl
  | ⟨25, _⟩ => rfl
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => rfl
  | ⟨30, _⟩ => rfl
  | ⟨_ + 31, h⟩ => absurd h (by omega)

theorem gprReg_injective {j k : Fin 31} (h : gprReg j = gprReg k) : j = k := by
  have := gprIdx_gprReg j
  rw [h, gprIdx_gprReg] at this
  exact (Option.some.inj this).symm

theorem gprReg_ne_PSTATE (k : Fin 31) : gprReg k ≠ Register.PSTATE := by
  intro h
  have := gprIdx_gprReg k
  rw [h] at this
  exact absurd this (by simp [gprIdx])

/-- `t` with `R k` set to `v`. -/
def setVal (t : SailState) (k : Fin 31) (v : BitVec 64) : SailState :=
  { t with regs := t.regs.insert (gprReg k) (cast (gprReg_type k).symm v) }

theorem set_R_run (t : SailState) (v : BitVec 64) : ∀ k : Fin 31,
    (set_R k.val v).run t = EStateM.Result.ok () (setVal t k v)
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨19, _⟩ => rfl
  | ⟨20, _⟩ => rfl
  | ⟨21, _⟩ => rfl
  | ⟨22, _⟩ => rfl
  | ⟨23, _⟩ => rfl
  | ⟨24, _⟩ => rfl
  | ⟨25, _⟩ => rfl
  | ⟨26, _⟩ => rfl
  | ⟨27, _⟩ => rfl
  | ⟨28, _⟩ => rfl
  | ⟨29, _⟩ => rfl
  | ⟨30, _⟩ => rfl
  | ⟨_ + 31, h⟩ => absurd h (by omega)

theorem regVal_setVal (t : SailState) (k j : Fin 31) (v : BitVec 64) :
    regVal (setVal t k v) j = if j = k then some v else regVal t j := by
  unfold regVal setVal
  simp only [Std.ExtDHashMap.get?_insert]
  by_cases h : j = k
  · subst h; simp
  · have hne : (gprReg k == gprReg j) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun e => h (gprReg_injective e).symm
    simp [hne, h]

theorem setVal_PSTATE (t : SailState) (k : Fin 31) (v : BitVec 64) :
    (setVal t k v).regs.get? Register.PSTATE = t.regs.get? Register.PSTATE := by
  unfold setVal
  simp only [Std.ExtDHashMap.get?_insert]
  have hne : (gprReg k == Register.PSTATE) = false := by
    simp only [beq_eq_false_iff_ne]; exact gprReg_ne_PSTATE k
  simp [hne]

theorem setVal_mem (t : SailState) (k : Fin 31) (v : BitVec 64) : (setVal t k v).mem = t.mem := rfl

end Equiv
