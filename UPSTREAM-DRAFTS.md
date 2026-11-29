# Upstream report drafts (NOT sent: outward-facing, Adam decides)

## 1. lean-sail: global `CoeT Int x Nat` silently truncates; breaks sail-arm's signed `asl_Int`
- Where: lean-sail `Sail/Sail.lean` lines 73–74 (tag v10, e4745c82fe329f162700020dcd31da6b342473b9):
  `instance : CoeT Int x Nat where coe := x.toNat`.
- Effect: Sail's Lean backend emits `if is_unsigned then pure (BitVec.toNat x) else (do …; pure (BitVec.toInt x))`
  for sail-arm's `asl_Int` (generated `Armv9/Builtins.lean` 177–185; Sail source `src/builtins.sail` 132–137
  is correct). Lean types the `if` as `SailM Nat` and the coercion turns `x.toInt` into `x.toInt.toNat`.
- Minimal reproduction (kernel-checked, axioms propext/Classical.choice/Quot.sound only):
  `(asl_Int (BitVec.allOnes 64) false).run t = EStateM.Result.ok (0 : Int) t := by rfl`
  whereas Arm's SInt(0xFFFF_FFFF_FFFF_FFFF) = -1. File: `PVMEquiv/AslInt.lean`.
- Impact: ~476 `asl_Int` call sites in sail-arm v9.4-a's Lean (SMULH, SDIV, SMADDL, signed SIMD/SVE/SME).
- Suggested fix: remove or scope the coercion; and/or have the backend annotate join-point types (Int).
- Versions: Sail 996bda46dbda6fdf1290fa2ffb01a3eac7536746, sail-arm 329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8, Lean v4.36.0.

## 2. Sail Lean backend, `-lean-real-numbers`: generated lakefile.toml is malformed
- The mathlib `[[require]]` is emitted as
  `git = "https://github.com/leanprover-community/mathlib4-nightly-testing"rev = "v4.29.0"`
  (missing newline before `rev`, so the TOML is invalid), and pins the nightly-testing repo at v4.29.0
  rather than a mathlib matching the emitted `lean-toolchain`.

## 3. Sail Lean backend, `-lean-real-numbers`: stray `open Defs` in the Real template
- `src/sail_lean_backend/Sail/Real.lean` line 9 `open Defs`; generated `Armv9/Real.lean` fails with
  "unknown namespace `Defs`". (The FakeReal template has no such line.) Removing it fixes the build.

## Note (not a bug): sail-arm's default Lean build uses Float for `real`
- Without `-lean-real-numbers`, `real := Float` (`Sail/FakeReal.lean`), so integer divide
  (`RoundTowardsZero (div_real (to_real a) (to_real b))`) is unprovable and inexact for large 64-bit
  operands. sail-arm's `make gen_lean` does not pass the flag. Possibly worth a README note upstream.
