/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equiv.Rel
open Armv9 Armv9.Functions

/-- sail-arm's generated `asl_Int x false` (Arm's SInt) returns 0 for x = -1, not -1. -/
theorem asl_Int_neg_one_is_zero (t : Equiv.SailState) :
    (asl_Int (BitVec.allOnes 64) false).run t = EStateM.Result.ok (0 : Int) t := by
  rfl

/-- …whereas Arm's SInt(-1) is -1. -/
example : (BitVec.allOnes 64).toInt = -1 := by decide

#print axioms asl_Int_neg_one_is_zero
