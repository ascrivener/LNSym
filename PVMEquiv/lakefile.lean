/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open Lake DSL

/-! Equivalence proofs: LNSym's semantics of the instructions the PVM recompiler emits, proved equal
to sail-arm's (Arm's ASL, translated by Sail). A proofs-only library (it may depend on Mathlib through
sail-arm; LNSym's executable semantics never import it).

The sail-arm Lean model is generated, not committed: run `scripts/regen-sail-arm.sh` first (pins and
the documented asl_Int patch are in that script). -/

require lnsym from ".."
require armv9 from "sail-arm-lean/arm-v9.4-a/lean/armv9"

package «pvm-equiv» where

@[default_target]
lean_lib Equiv where
  globs := #[.submodules `Equiv]
