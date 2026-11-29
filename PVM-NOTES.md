# Notes for the PVM-recompiler fork of LNSym (ascrivener/LNSym, working branch `main`)

## Trusted assumptions
- **No alignment faults.** LNSym's load/store semantics never fault on an unaligned address: they
  assume SCTLR_ELx.A = 0 and Normal memory, which is what Linux user space provides. The recompiler's
  memory templates emit LDR/STR at arbitrary guest addresses, so this assumption is load-bearing. It
  is not checked by the sail-arm differential tests (which keep accesses aligned; see the PVMDiff
  section); the load/store hardware co-simulation is meant to exercise unaligned and page-crossing
  accesses on real hardware.

## Changes to LNSym
- `Arm/BitVec.lean`: syntax categories `bvpat`/`bvpat_comp` renamed to `lnsym_bvpat`/`lnsym_bvpat_comp`.
  lean-sail (`Sail/BitVec.lean`) declares categories with the same names, so a module importing both
  LNSym and sail-arm's generated Lean failed with "environment already contains
  'Lean.Parser.Category.bvpat'". The rename is purely syntactic (only `match_bv` uses it).
- `lean-toolchain`: v4.36.0 (upstream v4.35.0); LNSym's `Arm` library builds unpatched otherwise.

## sail-arm and real numbers (UDIV/SDIV)
sail-arm's integer divide (`execute_aarch64_instrs_integer_arithmetic_div`, generated
`Armv9/Instrs64.lean` line 35851) computes `RoundTowardsZero (div_real (to_real a) (to_real b))`.

- With Sail's default Lean output, `real` is `Float`:
  `Armv9/FakeReal.lean` line 6 `abbrev real := Float`, line 36 `def to_real (x : Int) : real := Float.ofInt x`,
  lines 30/33 `round_down`/`round_up` via `Float.floor/ceil.toInt64`. Source: Sail
  `src/sail_lean_backend/Sail/FakeReal.lean` (Sail commit 996bda46dbda6fdf1290fa2ffb01a3eac7536746),
  selected in `src/sail_lean_backend/sail_plugin_lean.ml` lines 339–341 unless `-lean-real-numbers` is given.
  Consequences: (1) Float operations are opaque to the kernel, so nothing about divide is provable;
  (2) an IEEE double has a 53-bit significand, so the quotient is wrong for large 64-bit operands.
- Sail's flag **`-lean-real-numbers`** (sail_plugin_lean.ml lines 132–135, "enable real numbers
  (in particular, depend on mathlib)") selects `Sail/Real.lean`: `abbrev real := ℝ`, `to_real x := x`,
  floor/ceil via `⌊x⌋`/`⌈x⌉`. sail-arm's `arm-v9.4-a/Makefile` (`gen_lean`, commit
  329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8) does not pass it. So this is a configuration choice of the
  default build, not a bug in Sail; regenerating with the flag should make divide provable.
- Sail's C backend uses exact rationals (`typedef mpq_t real`, `lib/sail.h` line 460), so the C emulator
  is correct either way.

## LNSym lemmas our proofs must not use (bv_decide / native_decide / bv_check)
- `Arm/Insts/Common.lean`: `Aligned_AddWithCarry_64_4`, `Aligned_BitVecAdd_64_4`, `Aligned_BitVecSub_64_4`,
  `sgt_iff_n_eq_v_and_z_eq_0_{32,64}`, `sle_iff_not_n_eq_v_and_z_eq_0_{32,64}`, `zero_iff_z_eq_one`,
  `shift_le`, `shift_{left,right}_common_aux_*` (and native_decide examples).
- `Arm/Memory/MemoryProofs.lean`: `Memory.read_write_bytes_different`.
- `Arm/Memory/SeparateProofs.lean`: `mem_subset*` lemmas via `bv_check` (so `simp_mem` is unusable).
- `Arm/State.lean`, `Arm/BVDecideEnums.lean`: private bv_decide enum helpers.

## Equivalence pilot (PVMEquiv/)
`PVMEquiv/{Rel,Inj,Ops,Add}.lean`: `ArmSailRel`, `ArmSailRel_functional`, and `add64_equiv`
(ADD shifted register, LSL #0, 64-bit, no flags) — LNSym ≡ sail-arm's
`decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg`. Axioms: propext,
Classical.choice, Quot.sound. Built as a separate lake project requiring LNSym and the generated sail-arm
Lean (`lakefile.lean.scratch` shows the scratchpad layout).

## sail-arm Lean bug: signed `asl_Int` truncates negatives to 0
- Proof: `PVMEquiv/AslInt.lean`, `asl_Int_neg_one_is_zero`: `(asl_Int (BitVec.allOnes 64) false).run t = .ok 0 t`
  (Arm's SInt(-1) is -1).
- Sail source is right (`sail-arm/arm-v9.4-a/src/builtins.sail` 132–137). Generated
  `Armv9/Builtins.lean` 177–185 types the `if` from its first branch (`pure (BitVec.toNat x) : SailM Nat`);
  the else-branch `pure (BitVec.toInt x)` is accepted via lean-sail's global truncating coercion
  `instance : CoeT Int x Nat where coe := x.toNat` (lean-sail `Sail/Sail.lean` 73–74, v10 = e4745c8).
- ~476 `asl_Int` call sites; affects SMULH (`execute_..._mul_widening_64_128hi`), SDIV, signed SIMD ops.
- Policy: every added instruction is also differentially tested against sail-arm's C emulator (no such coercion).

## Semantics added in this fork
- `Arm/Insts/DPR/Data_processing_three_source.lean`: MSUB (32/64), SMULH, UMULH.
- `Arm/Insts/DPR/Data_processing_one_source.lean`: CLZ, RBIT (32/64), via core `BitVec.clz` / `BitVec.reverse`.
- `Arm/Insts/DPR/Data_processing_two_source.lean`: UDIV, SDIV (32/64), via core `BitVec.udiv` / `BitVec.sdiv`
  (x / 0 = 0; round toward zero; INT_MIN / -1 = INT_MIN — checked by `decide`).
- `Arm/Insts/BR/Uncond_branch_reg.lean`: BR Xn (alongside RET).
- New class `BranchInst.Test_branch` (`Arm/Decode/BR.lean`, `Arm/Insts/BR/Test_branch.lean`): TBZ, TBNZ
  (W and X forms). Checked by the sail-arm differential test (`PVMDiff.randBranch`); not in `BR.rand`,
  since the hardware harness runs one instruction in line and a taken branch would skip its epilogue.
- New class `DataProcRegInst.Conditional_compare` (`Arm/Decode/DPR.lean`,
  `Arm/Insts/DPR/Conditional_compare.lean`): CCMN, CCMP, 32/64-bit, register and immediate forms.
  In `DPR.rand`, so checked by both the sail-arm differential test and the hardware co-simulation.
- Kernel-only step lemmas for both: `PVMLemmas/TestCompare.lean`.
- `Arm/Insts/LDST/Reg_imm.lean`: LDRH/STRH and LDRSB/LDRSH/LDRSW (unsigned-offset and post-indexed forms),
  via a separate `reg_imm_signed_load` so the existing paths are unchanged.
- New class `LDSTInst.Reg_reg_offset` (`Arm/Decode/LDST.lean`, decoder in `Arm/Decode.lean`,
  exec `Arm/Insts/LDST/Reg_reg_offset.lean`): GPR, option = 011 (LSL/UXTX), S ∈ {0,1}, all sizes,
  stores, zero-extending and sign-extending loads. Other extend options report Unimplemented.
- `Arm/Decode.lean` `mayModifiedRegs`: GPR sign-extending loads (opc = 1x) now count as loads.
- New class `DataProcImmInst.Extract` (`Extract_cls {sf, op21, N, o0, Rm, imms, Rn, Rd}`), exec
  `Arm/Insts/DPI/Extract.lean`: EXTR 32/64 (and ROR immediate), with a cosim generator.

## Sail `-lean-real-numbers` output needs two fixes (scratchpad copy only)
- Generated `lakefile.toml`: the mathlib `[[require]]` lacks a newline before `rev` and points at
  `mathlib4-nightly-testing` v4.29.0; changed to `leanprover-community/mathlib4` v4.36.0.
- Generated `Armv9/Real.lean` line 9 `open Defs` fails ("unknown namespace `Defs`"); it comes from Sail's
  template `src/sail_lean_backend/Sail/Real.lean` line 9. Removed.

## Proof status (PVMEquiv/, all axioms propext/Classical.choice/Quot.sound)
| Instruction | Theorem | Witness corollary |
|---|---|---|
| ADD (shifted reg, LSL #0, 64) | `add64_equiv`, `add64_exact` | `add64_equiv_default` |
| MSUB (64) | `msub64_equiv` | `msub64_equiv_default` |
| UMULH | `umulh_equiv` | `umulh_equiv_default` |
| SMULH | `smulh_equiv` (needs the asl_Int patch) | `smulh_equiv_default` |
| EXTR (64-bit) | `extr64_equiv` | `extr64_equiv_default` |
| CLZ (64) | `clz64_equiv` (via `loop_search`, `HighestSetBit_eq`, `search_clz`) | `clz64_equiv_default` |
| RBIT (64) | `rbit64_equiv` (via `loop_rbit`) | `rbit64_equiv_default` |
| MSUB (32) | `msub32_equiv` | `msub32_equiv_default` |
| EXTR (32), valid encodings `imms < 32` | `extr32_equiv` | `extr32_equiv_default` (imms = 5) |
| CLZ (32) | `clz32_equiv` | `clz32_equiv_default` |
| RBIT (32) | `rbit32_equiv` | `rbit32_equiv_default` |
Relation: `ArmSailRel`, `ArmSailRel_functional`; witness `rel_default_t₀`.
Hypothesis `imms.toNat < 32` on `extr32_equiv`: valid encodings only; the recompiler never emits 32-bit EXTR with imms ≥ 32 (both models reject it: sail-arm `Error_Undefined`, LNSym `Illegal`). Approved by the parent 2026-11-29.
32-bit forms state that `Xd` holds the zero-extended 32-bit result on both sides (`Equiv/W32.lean`: `X_read32_rel`, `X_set32_run`, `write_gpr_zr32`).
Not yet: UDIV/SDIV (real-number issue; route (b)), loads/stores, BR (route (b)). These are covered by
the differential tests below instead.

## sail-arm with `-lean-real-numbers` + Mathlib: V8Base fails to elaborate
After the two template fixes, `Armv9/V8Base.lean` fails with >100 errors like
"`__A64` is an internal constructor and should not be used directly" (line 19389, generated
`inductive __InstrEnc where | __A64 | __A32 | __T16 | __T32`). The same code builds without Mathlib.
Not pursued further; UDIV/SDIV stay on the C-emulator route for now. A Mathlib-free exact `real`
(e.g. rationals, like the C backend's mpq) substituted for FakeReal would avoid it.

## Co-simulation on AArch64 hardware
- `.github/workflows/cosim-arm64.yml` (ubuntu-24.04-arm; push to main, PRs, dispatch) builds `lnsym`
  and runs `lake exe lnsym --num-tests N` (default 200 per instruction class).
- Fork additions: generators for MSUB (32/64), SMULH, UMULH (Ra = 31), UDIV, SDIV (32/64), CLZ, RBIT (32/64),
  CCMN/CCMP (32/64, register and immediate);
  `Arm/Cosim.lean` `input_regState` now draws each GPR from `edge_values` with probability 1/2.
- The harness simulates one register-only instruction; loads/stores and BR need a different harness
  (memory and PC), not yet written.

## Upstream modules that fail at Lean v4.36.0 (not caused by fork changes)
Checked on upstream 9dbef10 with only the toolchain changed: `Tests.Tactics.CSE` (`#guard_msgs` text),
`Arm.Memory.SeparateProofs` and `Proofs.SHA512.SHA512_block_armv8_rules` (cached LRAT certificates no longer
verify). Each was confirmed failing on unmodified upstream with only `lean-toolchain` bumped.
Fixed on the fork, so upstream `ci.yml` runs its full suite with nothing skipped:
- `Tests.Tactics.CSE`: `#guard_msgs` expected text updated to v4.36's output. CSE now numbers hypotheses
  in a different order; the goals are otherwise unchanged.
- `Arm.Memory.SeparateProofs` (15 of 16 certificates) and `Proofs.SHA512.SHA512_block_armv8_rules` (2):
  LRAT certificates regenerated with `bv_decide?` at v4.36 under the same file names, with the `bv_check`
  calls unchanged. These are upstream's own bv_decide proofs; no fork theorem uses bv_decide or bv_check.
- Five dependents were hidden behind those three and only surfaced once they built. Each was confirmed
  failing identically on unmodified upstream with the same three fixes and the toolchain bump:
  - `Proofs.Popcount32`, `Proofs.Experiments.Abs.Abs`, `Proofs.Experiments.Max.MaxTandem`: `#guard_msgs`
    on `#print axioms` output. Only the generated `_native.bv_decide.ax_1_N` indices moved.
  - `Proofs.Experiments.VCGen.AddLoopVCGen`, `Proofs.Experiments.VCGen.Popcount32VCGen`: v4.36's
    experimental `vcgen` hands back the verification conditions split differently (an unreachable PC
    case survives; `arm_vc_final` leaves the three postcondition parts as separate goals). The closing
    tactics were restructured per goal shape; the theorem statements are unchanged.

## PVMEquiv build (option 1, decided by Adam)
- `PVMEquiv/scripts/regen-sail-arm.sh`: builds Sail at 996bda4 (opam, OCaml 5.2.1), generates sail-arm
  329d500's Lean, applies the asl_Int patch (exactly one match required; idempotent), sets Lean v4.36.0.
  The generated model is not committed (`PVMEquiv/sail-arm-lean`, gitignored).
- asl_Int patch, exact diff (generated `Armv9/Builtins.lean`, line 180):
  `-    then (pure (BitVec.toNat x))`
  `+    then (pure ((BitVec.toNat x : Int)))`
  Regression test: `Equiv/AslInt.lean` (`asl_Int_signed_neg_one`: SInt(-1) = -1).
- `PVMEquiv/scripts/axiom-check.sh`: generates `AxiomCheck.lean` importing every module under `Equiv/`
  and fails unless every theorem uses only propext / Classical.choice / Quot.sound.
- `.github/workflows/pvm-equiv.yml`: nightly + workflow_dispatch; caches the opam switch and the generated
  Lean + oleans; builds V8Base and SysregsAutogen one at a time (measured total peak 12.4 GB, largest single
  process 11.1 GB, on 15 GB; fits a 16 GB runner).
- `Equiv/CoeAudit.lean`: `#coe_audit` lists, for each function we prove against, the reachable definitions
  that use `Int.toNat` (the form lean-sail's `CoeT Int x Nat` takes after elaboration).

- **CSINC/CSINV/CSNEG** (DPR.Conditional_select): implemented per the Arm ARM (else_inv = op, else_inc = op2<0>; S=1 or op2<1>=1 stays Unimplemented). The generator now randomises op and op2<0>.

## Differential tests vs sail-arm's C emulator (PVMDiff/, route (b))
- `PVMDiff/harness.sail`: entry point added to sail-arm's C build. It reads test vectors from a binary
  loaded with `-b 0x90000000,tests.bin` (per test: opcode, X0–X30, NZCV, two scratch words at
  0x80000000), runs one instruction at 0x1000 per test (`__InitSystem`, `__TopLevel`, `__CycleEnd`),
  and prints PC, NZCV, X0–X30 and the scratch words. Memory goes through the `emulator_read_mem` /
  `emulator_write_mem` externs.
- `PVMDiff/build-c.sh OUT_DIR`: builds it at the Sail / sail-arm commits pinned in
  `PVMEquiv/scripts/regen-sail-arm.sh`, sharing that script's work directory and opam switch.
- `pvmdiff gen N tests.bin lnsym.txt` (`PVMDiff/Main.lean`): random tests from upstream's DPI/DPR/hint
  generators (with the fork's additions, including UDIV/SDIV), plus fork templates for loads/stores
  (unsigned-offset and register-offset, all GPR sizes, sign-extending loads) and branches (B, BL,
  B.cond, CBZ/CBNZ, BR, RET; upstream's `BR.rand` only generates hints). Operands are edge-biased
  (`Cosim.rand_operand`). LNSym's result for each test goes to `lnsym.txt`, with `.insts` and `.inputs`.
- `scripts/pvmdiff-compare.py lnsym.txt sail.txt lnsym.txt.insts`: prints each mismatch with its
  encoding, the differing fields and the full inputs; exits 1 on any mismatch.
- `.github/workflows/pvm-diff.yml`: nightly and on demand (default 100000 tests), with the built
  emulator cached.
- Results (2026-11-29): 20000/20000 agree, including about 1900 taken branches.
- Alignment: sail-arm's harness runs at EL3 with the MMU off, so data memory is Device and an
  unaligned access faults. LNSym does not model alignment (real hardware with Normal memory, as in
  user space, allows unaligned GPR accesses). The templates therefore keep every access aligned; the
  first 200-test run had 8 mismatches, all unaligned register-offset accesses, before that fix.
  **Not covered here: unaligned loads/stores.** Covering them needs page tables with Normal memory in
  the harness, or the hardware co-simulation.
