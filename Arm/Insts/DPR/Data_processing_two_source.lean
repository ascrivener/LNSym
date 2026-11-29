/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Yan Peng
-/
-- LSLV, LSRV, ASRV, RORV (32-, 64-bit); UDIV, SDIV (32-, 64-bit; PVM-recompiler fork)

import Arm.Decode
import Arm.Insts.Common
import Arm.Insts.CosimM

----------------------------------------------------------------------

namespace DPR

open BitVec

@[state_simp_rules]
def exec_data_processing_shift
  (inst : Data_processing_two_source_cls) (s : ArmState) : ArmState :=
  let datasize := 32 <<< inst.sf.toNat
  let shift_type := decode_shift $ extractLsb' 0 2 inst.opcode
  let operand2 := read_gpr_zr datasize inst.Rm s
  let amount := BitVec.ofInt 6 (operand2.toInt % datasize)
  let operand := read_gpr_zr datasize inst.Rn s
  let result := shift_reg operand shift_type amount
  -- State Update
  let s := write_gpr_zr datasize inst.Rd result s
  let s := write_pc ((read_pc s) + 4#64) s
  s

/-- UDIV / SDIV (32-, 64-bit). Arm: division by zero gives 0; the quotient rounds toward zero;
    `INT_MIN / -1` wraps to `INT_MIN`. Lean core's `BitVec.udiv` / `BitVec.sdiv` have exactly these
    semantics (`x / 0 = 0`, `sdiv` divides magnitudes). (PVM-recompiler fork.) -/
@[state_simp_rules]
def exec_data_processing_div (unsigned : Bool)
  (inst : Data_processing_two_source_cls) (s : ArmState) : ArmState :=
  let datasize := 32 <<< inst.sf.toNat
  let operand1 := read_gpr_zr datasize inst.Rn s
  let operand2 := read_gpr_zr datasize inst.Rm s
  let result := if unsigned then operand1.udiv operand2 else operand1.sdiv operand2
  -- State Update
  let s := write_gpr_zr datasize inst.Rd result s
  let s := write_pc ((read_pc s) + 4#64) s
  s

@[state_simp_rules]
def exec_data_processing_two_source
  (inst : Data_processing_two_source_cls) (s : ArmState) : ArmState :=
  match inst.S, inst.opcode with
  | 0b0#1, 0b001000#6 -- LSLV 32-, 64-bit
  | 0b0#1, 0b001001#6 -- LSRV 32-, 64-bit
  | 0b0#1, 0b001010#6 -- ASRV 32-, 64-bit
  | 0b0#1, 0b001011#6 -- RORV 32-, 64-bit
    => exec_data_processing_shift inst s
  | 0b0#1, 0b000010#6 => exec_data_processing_div true inst s  -- UDIV 32-, 64-bit (fork)
  | 0b0#1, 0b000011#6 => exec_data_processing_div false inst s -- SDIV 32-, 64-bit (fork)
  | _, _ => write_err (StateError.Unimplemented s!"Unsupported {inst} encountered!") s

----------------------------------------------------------------------

def Data_processing_two_source_cls.shift.rand
  (opcode : BitVec 6) : Cosim.CosimM (Option (BitVec 32)) := do
  let inst : Data_processing_two_source_cls :=
    { sf := ← BitVec.rand 1,
      S := 0b0#1,
      Rm := ← GPRIndex.rand,
      opcode := opcode,
      Rn := ← GPRIndex.rand,
      Rd := ← GPRIndex.rand
    }
  pure (some inst.toBitVec32)

/-- Generate random instructions of Data_processing_two_source_cls class. -/
def Data_processing_two_source_cls.rand : List (Cosim.CosimM (Option (BitVec 32))) :=
  [ Data_processing_two_source_cls.shift.rand 0b001000#6,
    Data_processing_two_source_cls.shift.rand 0b001001#6,
    Data_processing_two_source_cls.shift.rand 0b001010#6,
    Data_processing_two_source_cls.shift.rand 0b001011#6,
    Data_processing_two_source_cls.shift.rand 0b000010#6, -- UDIV (fork)
    Data_processing_two_source_cls.shift.rand 0b000011#6  -- SDIV (fork)
  ]

end DPR
