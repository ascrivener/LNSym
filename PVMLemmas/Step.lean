/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm.Exec

/-!
# Step lemmas for the PVM recompiler proofs

Kernel-only (no `bv_decide`, `native_decide` or `bv_check`), depending only on LNSym's `Arm`.
Every theorem in `PVMLemmas.*` is checked by `scripts/pvmlemmas-axiom-check.sh` to use only
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace PVMLemmas

/-- An error-free state whose PC fetches `raw`, which decodes to `inst`, steps by `exec_inst inst`. -/
theorem stepi_eq_exec (s : ArmState) (raw : BitVec 32) (inst : ArmInst)
    (herr : read_err s = .None)
    (hf : fetch_inst (read_pc s) s = some raw)
    (hd : decode_raw_inst raw = some inst) :
    stepi s = exec_inst inst s :=
  stepi_eq_of_fetch_inst_of_decode_raw_inst s (read_pc s) raw inst herr rfl hf hd

end PVMLemmas
