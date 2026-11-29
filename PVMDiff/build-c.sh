#!/usr/bin/env bash
# Build sail-arm's C emulator with the differential-testing entry point (PVMDiff/harness.sail).
#
#   PVMDiff/build-c.sh OUT_DIR        # writes OUT_DIR/armv9
#
# Sail and sail-arm are taken at the commits pinned in PVMEquiv/scripts/regen-sail-arm.sh, in the
# same work directory (PVMEquiv/.regen, or $WORK; $OPAMROOT overrides the opam root), so the Lean
# model and the C emulator come from the same sources. Missing pieces are installed (opam switch
# `sail`) or fetched. Needs opam, gmp, zlib, z3 and gcc. The opam packages match
# regen-sail-arm.sh so the two can share a cached switch.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(dirname "$HERE")"
REGEN="$ROOT/PVMEquiv/scripts/regen-sail-arm.sh"
pin() { sed -n "s/^$1=\([^ ]*\).*/\1/p" "$REGEN"; }
SAIL_COMMIT=$(pin SAIL_COMMIT)
SAIL_ARM_COMMIT=$(pin SAIL_ARM_COMMIT)
OCAML=$(pin OCAML)
[ -n "$SAIL_COMMIT" ] && [ -n "$SAIL_ARM_COMMIT" ] && [ -n "$OCAML" ] \
  || { echo "could not read pins from $REGEN" >&2; exit 1; }

OUT="${1:?usage: build-c.sh OUT_DIR}"
mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"
WORK="${WORK:-$ROOT/PVMEquiv/.regen}"
mkdir -p "$WORK"
export OPAMROOT="${OPAMROOT:-$WORK/opam}" OPAMYES=1

# --- Sail (same steps as regen-sail-arm.sh) ------------------------------------------------------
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
SD="$(sail --dir)"

# --- sail-arm, at the pin -----------------------------------------------------------------------
if [ ! -d "$WORK/sail-arm" ]; then
  git init -q "$WORK/sail-arm" && git -C "$WORK/sail-arm" fetch -q --depth 1 https://github.com/rems-project/sail-arm "$SAIL_ARM_COMMIT"
  git -C "$WORK/sail-arm" checkout -q FETCH_HEAD
fi
HEAD_SHA=$(git -C "$WORK/sail-arm" rev-parse HEAD)
[ "$HEAD_SHA" = "$SAIL_ARM_COMMIT" ] \
  || { echo "sail-arm at $HEAD_SHA, expected the pin $SAIL_ARM_COMMIT" >&2; exit 1; }

# --- C generation and compilation ---------------------------------------------------------------
# The source list is sail-arm's own C build list (its Makefile), plus harness.sail as the entry
# point. Sail memoizes z3's answers (by default in arm-v9.4-a/sail_smt_cache), so the first run is
# slower than later ones. Set Z3_MEMO to a file path to keep that cache elsewhere (e.g. a CI cache).
MEMO=()
if [ -n "${Z3_MEMO:-}" ]; then mkdir -p "$(dirname "$Z3_MEMO")"; MEMO=(--memo-z3-path "$(cd "$(dirname "$Z3_MEMO")" && pwd)/$(basename "$Z3_MEMO")"); fi
cd "$WORK/sail-arm/arm-v9.4-a"
SRCS="src/prelude.sail src/decode_start.sail src/builtins.sail src/v8_base.sail src/stubs.sail
  src/interrupts.sail src/interface.sail src/devices.sail src/impdefs.sail src/mem.sail
  src/sysregs_autogen.sail src/sysregs.sail src/reset.sail src/instrs32.sail src/instrs64.sail
  src/instrs64_sve.sail src/instrs64_sme.sail src/decode_end.sail src/fetch.sail
  src/map_clauses.sail src/event_clauses.sail"
# shellcheck disable=SC2086
time sail -c -O -Oconstant_fold "${MEMO[@]}" $SRCS "$HERE/harness.sail" -o "$OUT/armv9"
time gcc -O1 -DHAVE_SETCONFIG "$OUT/armv9.c" "$SD"/lib/*.c -lgmp -lz -I "$SD/lib/" -o "$OUT/armv9"
rm -f "$OUT/armv9.c" "$OUT/armv9.h"
echo "built $OUT/armv9"
