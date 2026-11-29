/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Rel
open Armv9 Armv9.Functions

/-!
# Regression test for the asl_Int patch

sail-arm's generated `asl_Int` truncated the signed branch to `Nat` through lean-sail's global
`CoeT Int x Nat` coercion, so SInt(-1) was 0 (`(asl_Int (BitVec.allOnes 64) false).run t = .ok 0 t`
held by `rfl` before the patch; see PVM-NOTES.md). `scripts/regen-sail-arm.sh` applies a one-token
`Int` ascription. These theorems check the patch is in effect: SInt(-1) = -1 and UInt(-1) = 2^64 - 1.
-/

theorem asl_Int_signed_neg_one (t : Equiv.SailState) :
    (asl_Int (BitVec.allOnes 64) false).run t = EStateM.Result.ok (-1 : Int) t := by
  rfl

theorem asl_Int_unsigned_all_ones (t : Equiv.SailState) :
    (asl_Int (BitVec.allOnes 64) true).run t = EStateM.Result.ok (18446744073709551615 : Int) t := by
  rfl
