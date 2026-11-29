/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Fork addition (ascrivener/LNSym): TBZ, TBNZ.
-/

-- TBZ, TBNZ

import Arm.Decode
import Arm.State
import Arm.Insts.Common
import Arm.BitVec
import Arm.Insts.CosimM

namespace BR

open BitVec

/-- The branch target: the pc plus `SignExtend(imm14:'00', 64)`. -/
@[state_simp_rules]
def Test_branch_inst.branch_taken_pc (inst : Test_branch_cls) (pc : BitVec 64) : BitVec 64 :=
  pc + signExtend 64 (inst.imm14 ++ 0b00#2)

/-- Arm ARM (TBZ/TBNZ): `bit_pos = UInt(b5:b40)`; branch when `X[t]<bit_pos> == op`. For
    `b5 = 0` (the W form) `bit_pos < 32`, so reading the 64-bit register gives the same bit. -/
@[state_simp_rules]
def Test_branch_inst.condition_holds (inst : Test_branch_cls) (s : ArmState) : Bool :=
  let bit_pos := (inst.b5 ++ inst.b40).toNat
  let operand := read_gpr_zr 64 inst.Rt s
  operand.getLsbD bit_pos == (inst.op == 1#1)

@[state_simp_rules]
def exec_test_branch (inst : Test_branch_cls) (s : ArmState) : ArmState :=
  let orig_pc := read_pc s
  let next_pc := if Test_branch_inst.condition_holds inst s then
                   Test_branch_inst.branch_taken_pc inst orig_pc
                 else
                   orig_pc + 4#64
  write_pc next_pc s

/-- Random TBZ/TBNZ instructions (random bit, polarity, register; offset +8). Not in `BR.rand`:
    the hardware co-simulation template runs one instruction in line and compares registers
    only, so a taken branch would skip its epilogue. The sail-arm differential test
    (`PVMDiff`), which compares the pc, draws TBZ/TBNZ itself. -/
def Test_branch_cls.rand : Cosim.CosimM (Option (BitVec 32)) := do
  let inst : Test_branch_cls :=
    { b5    := ← BitVec.rand 1,
      op    := ← BitVec.rand 1,
      b40   := ← BitVec.rand 5,
      imm14 := 2#14,
      Rt    := ← GPRIndex.rand }
  pure (some (inst.toBitVec32))

end BR
