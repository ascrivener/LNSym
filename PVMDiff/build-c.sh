#!/usr/bin/env bash
# Build sail-arm's C emulator with the differential-testing entry point (harness.sail).
set -euo pipefail
S=${PVMDIFF_WORK:?set PVMDIFF_WORK to the dir holding opamroot/ and sail-arm/}
export PATH=$S/opamroot/sail/bin:$PATH
SD=$S/opamroot/sail/share/sail
A=$S/sail-arm/arm-v9.4-a
cd "$A"
SRCS="src/prelude.sail src/decode_start.sail src/builtins.sail src/v8_base.sail src/stubs.sail src/interrupts.sail src/interface.sail src/devices.sail src/impdefs.sail src/mem.sail src/sysregs_autogen.sail src/sysregs.sail src/reset.sail src/instrs32.sail src/instrs64.sail src/instrs64_sve.sail src/instrs64_sme.sail src/decode_end.sail src/fetch.sail src/map_clauses.sail src/event_clauses.sail"
mkdir -p "$S/c"
time sail -c -O -Oconstant_fold -memo_z3 $SRCS "$(dirname "$0")/harness.sail" -o "$S/c/armv9"
time gcc -O1 -DHAVE_SETCONFIG "$S/c/armv9.c" $SD/lib/*.c -lgmp -lz -I $SD/lib/ -o "$S/c/armv9"
