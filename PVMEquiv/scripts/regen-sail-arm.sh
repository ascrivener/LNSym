#!/usr/bin/env bash
# Regenerate sail-arm's Lean model from pinned commits, apply the documented asl_Int patch, and
# prepare it as a lake package at PVMEquiv/sail-arm-lean/arm-v9.4-a/lean/armv9.
#
#   scripts/regen-sail-arm.sh            # full regeneration (needs opam, gmp, z3)
#   scripts/regen-sail-arm.sh patch DIR  # only apply the patch(es) to an already generated armv9 dir
set -euo pipefail

SAIL_COMMIT=996bda46dbda6fdf1290fa2ffb01a3eac7536746        # rems-project/sail (master, 2026-11-26)
SAIL_ARM_COMMIT=329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8    # rems-project/sail-arm (2026-11-26)
LEAN_TOOLCHAIN="leanprover/lean4:v4.36.0"
OCAML=ocaml-base-compiler.5.2.1

HERE="$(cd "$(dirname "$0")/.." && pwd)"                    # PVMEquiv/
WORK="${WORK:-$HERE/.regen}"
OUT="$HERE/sail-arm-lean"

# --- the asl_Int patch ------------------------------------------------------------------------
# sail-arm's generated `asl_Int` types its `if` from the unsigned branch (SailM Nat), so lean-sail's
# global `CoeT Int x Nat` (= Int.toNat) silently truncates the signed branch: SInt(-1) = 0. The fix is
# a one-token Int ascription on the unsigned branch. See PVM-NOTES.md and Equiv/AslInt.lean.
patch_armv9() {
  local dir="$1" f="$1/Armv9/Builtins.lean"
  local before='    then (pure (BitVec.toNat x))'
  local after='    then (pure ((BitVec.toNat x : Int)))'
  if grep -qxF "$after" "$f"; then echo "asl_Int patch already applied"; return; fi
  local n; n=$(grep -cxF "$before" "$f" || true)
  if [ "$n" != "1" ]; then echo "asl_Int patch: expected exactly 1 match in $f, found $n" >&2; exit 1; fi
  sed -i "s/^    then (pure (BitVec.toNat x))\$/    then (pure ((BitVec.toNat x : Int)))/" "$f"
  grep -qxF "$after" "$f" || { echo "asl_Int patch failed" >&2; exit 1; }
  echo "applied asl_Int patch to $f"
}

if [ "${1:-}" = "patch" ]; then patch_armv9 "$2"; exit 0; fi

mkdir -p "$WORK"
# --- Sail, from source at the pinned commit -----------------------------------------------------
export OPAMROOT="${OPAMROOT:-$WORK/opam}" OPAMYES=1
if [ ! -d "$WORK/sail" ]; then
  git init -q "$WORK/sail" && git -C "$WORK/sail" fetch -q --depth 1 https://github.com/rems-project/sail "$SAIL_COMMIT"
  git -C "$WORK/sail" checkout -q FETCH_HEAD
fi
if ! [ -x "$OPAMROOT/sail/bin/sail" ]; then
  opam init --bare --disable-sandboxing -n -q
  opam switch create sail "$OCAML"
  eval "$(opam env --switch=sail)"
  (cd "$WORK/sail" && opam pin add -n -y . && opam install -y sail sail_lean_backend)
fi
eval "$(opam env --switch=sail)"

# --- sail-arm, generate Lean ---------------------------------------------------------------------
if [ ! -d "$WORK/sail-arm" ]; then
  git init -q "$WORK/sail-arm" && git -C "$WORK/sail-arm" fetch -q --depth 1 https://github.com/rems-project/sail-arm "$SAIL_ARM_COMMIT"
  git -C "$WORK/sail-arm" checkout -q FETCH_HEAD
fi
(cd "$WORK/sail-arm/arm-v9.4-a" && rm -rf lean/armv9 lean.stamp && make gen_lean)

rm -rf "$OUT" && mkdir -p "$OUT/arm-v9.4-a/lean"
cp -r "$WORK/sail-arm/arm-v9.4-a/lean/armv9" "$OUT/arm-v9.4-a/lean/armv9"
ARMV9="$OUT/arm-v9.4-a/lean/armv9"
patch_armv9 "$ARMV9"
echo "$LEAN_TOOLCHAIN" > "$ARMV9/lean-toolchain"
(cd "$ARMV9" && lake update)
echo "sail-arm Lean ready at $ARMV9"
