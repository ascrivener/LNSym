/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm.Exec
import Armv9.Instrs64

/-!
# LNSym ↔ sail-arm: the register correspondence (pilot)
-/

open Armv9 Armv9.Functions

namespace Equiv

abbrev SailState := Sail.ConcurrencyInterfaceV1.SequentialState RegisterType
  Sail.ConcurrencyInterfaceV1.trivialChoiceSource

/-- sail-arm's register `R k`, k ≤ 30. -/
def gprReg : Fin 31 → Register
  | ⟨0, _⟩ => Register.R0
  | ⟨1, _⟩ => Register.R1
  | ⟨2, _⟩ => Register.R2
  | ⟨3, _⟩ => Register.R3
  | ⟨4, _⟩ => Register.R4
  | ⟨5, _⟩ => Register.R5
  | ⟨6, _⟩ => Register.R6
  | ⟨7, _⟩ => Register.R7
  | ⟨8, _⟩ => Register.R8
  | ⟨9, _⟩ => Register.R9
  | ⟨10, _⟩ => Register.R10
  | ⟨11, _⟩ => Register.R11
  | ⟨12, _⟩ => Register.R12
  | ⟨13, _⟩ => Register.R13
  | ⟨14, _⟩ => Register.R14
  | ⟨15, _⟩ => Register.R15
  | ⟨16, _⟩ => Register.R16
  | ⟨17, _⟩ => Register.R17
  | ⟨18, _⟩ => Register.R18
  | ⟨19, _⟩ => Register.R19
  | ⟨20, _⟩ => Register.R20
  | ⟨21, _⟩ => Register.R21
  | ⟨22, _⟩ => Register.R22
  | ⟨23, _⟩ => Register.R23
  | ⟨24, _⟩ => Register.R24
  | ⟨25, _⟩ => Register.R25
  | ⟨26, _⟩ => Register.R26
  | ⟨27, _⟩ => Register.R27
  | ⟨28, _⟩ => Register.R28
  | ⟨29, _⟩ => Register.R29
  | ⟨30, _⟩ => Register.R30
  | ⟨_ + 31, h⟩ => absurd h (by omega)

theorem gprReg_type : ∀ k : Fin 31, RegisterType (gprReg k) = BitVec 64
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

/-- The value of `R k` in `t`, if present. -/
def regVal (t : SailState) (k : Fin 31) : Option (BitVec 64) :=
  (t.regs.get? (gprReg k)).map (cast (gprReg_type k))

/-- sail-arm's view of GPR k: the value `get_R k` returns, if it runs without error. -/
def sailX (t : SailState) (k : Fin 31) : Option (BitVec 64) :=
  match (get_R k.val).run t with
  | .ok v _ => some v
  | .error _ _ => none

theorem get_R_run (t : SailState) : ∀ k : Fin 31, (get_R k.val).run t =
    match regVal t k with
    | some v => EStateM.Result.ok v t
    | none => EStateM.Result.error Sail.Error.Unreachable t
  | ⟨0, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨1, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨2, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨3, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨4, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨5, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨6, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨7, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨8, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨9, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨10, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨11, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨12, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨13, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨14, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨15, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨16, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨17, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨18, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨19, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨20, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨21, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨22, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨23, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨24, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨25, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨26, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨27, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨28, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨29, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨30, _⟩ => by simp only [regVal, gprReg, get_R, Armv9.Functions.read_gpr, Sail.ConcurrencyInterfaceV1.PreSail.readReg, EStateM.run]; cases hv : t.regs.get? _ <;> simp [hv, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, throw, throwThe, MonadExceptOf.throw, EStateM.throw] <;> rfl
  | ⟨_ + 31, h⟩ => absurd h (by omega)

theorem sailX_eq_regVal (t : SailState) (k : Fin 31) : sailX t k = regVal t k := by
  unfold sailX; rw [get_R_run]; cases regVal t k <;> rfl

end Equiv
