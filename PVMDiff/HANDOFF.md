# Handoff: LNSym-fork child (2026-11-29)

## Where things stand
- Fork `main` (ascrivener/LNSym) has merged PRs #1–#4:
  - pvm-recompiler work with the full upstream suite green at Lean v4.36 (8 upstream modules fixed, nothing skipped);
  - PVMLemmas, kernel-only (Step, Memory, Flags, Extend);
  - SMULH;
  - EXTR (64-bit).
- lean-isa pins LNSym 495319c, so PVMLemmas is importable there.
- **PR #5 is open:** 32-bit MSUB, EXTR, CLZ and RBIT equivalences. Ubuntu build, arm64 co-sim and the PVMLemmas check were green; the macOS co-sim was still running. Merge it on green with a merge commit, never a squash, because the children pin fork commits.
- **This branch (`diff-sail`) is WIP:** the C-emulator differential harness.
  - `PVMDiff/harness.sail` is the sail-arm entry point. It loads test vectors with `-b 0x90000000,tests.bin`, runs one instruction per test, and prints PC, NZCV, X0–X30 and two scratch words.
  - `PVMDiff/build-c.sh` builds it. It needs `PVMDIFF_WORK` holding `opamroot/` (the Sail switch) and `sail-arm/` at the pinned commits.
  - `PVMDiff/Main.lean` is the `pvmdiff gen N tests.bin lnsym.txt` executable. It generates tests (DPI/DPR/BR generators plus load/store templates in a scratch window), runs LNSym, and writes `.insts` and `.inputs` files.
  - `scripts/pvmdiff-compare.py` compares the outputs and prints `MISMATCH`, the encoding, the differing fields and the inputs.
  - Status: sail's C generation takes about 45 s and 4 GB. The gcc compile of the generated C had not yet been checked end to end, because the last build was in progress at handoff. The harness compiles through the Sail type checker; the last fix replaced `to_bits` with `get_slice_int`.

## Open items, in order
1. Merge PR #5 on green.
2. Finish the harness:
   - get build-c.sh to produce `c/armv9`;
   - run `armv9 -b 0x90000000,tests.bin > sail.txt`, then the compare script;
   - triage mismatches. Expected noise: sail-arm runs at EL3 with the MMU off, so unaligned accesses fault. The templates keep addresses aligned.
3. Add a nightly and on-demand workflow next to pvm-equiv, with the built emulator cached (the parent decided this). Require edge values plus random operands for every added instruction.
4. Load/store and BR hardware co-sim (needs a memory-capable co-sim harness).

## Decisions made (parent, relaying Adam)
- Fork `main` is the working branch; feature branches PR into it.
- Upstream modules broken by the toolchain are fixed, not skipped (option c).
- PVMLemmas is a kernel-only library over `Arm`. Decode lemmas stay with the encoder child (lean-isa).
- `extr32_equiv`'s hypothesis `imms.toNat < 32` is approved: valid encodings only, and the recompiler never emits 32-bit EXTR with imms ≥ 32.
- The C-emulator harness runs nightly and on demand, not per push.

## Next step
Run `PVMDiff/build-c.sh`, fix any gcc errors, then run 200 tests and compare.
