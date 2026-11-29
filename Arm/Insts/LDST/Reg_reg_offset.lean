/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- LDR/STR (register offset), GPR: STRB/LDRB, STRH/LDRH, STR/LDR (W, X), LDRSB/LDRSH/LDRSW.
-- Supported extend: option = 011 (LSL / UXTX), with S selecting a shift of `size` (or 0).

import Arm.Insts.LDST.Reg_imm

namespace LDST

open BitVec

@[state_simp_rules]
def exec_reg_reg_offset (inst : Reg_reg_offset_cls) (s : ArmState) : ArmState :=
  let inst_str := s!"{inst}"
  let SIMD? := inst.V = 1#1
  if SIMD? ∨ inst.option ≠ 0b011#3 then
    write_err (StateError.Unimplemented s!"Unsupported instruction {inst_str} encountered!") s
  else if not $ supported_reg_imm inst.size inst.opc false then
    write_err (StateError.Unimplemented s!"Unsupported instruction {inst_str} encountered!") s
  else
    let scale := inst.size.toNat
    let shift := if inst.S = 1#1 then scale else 0
    let offset := (read_gpr_zr 64 inst.Rm s) <<< shift
    let datasize := 8 <<< scale
    let regsize := if inst.size = 0b11#2 then some 64 else some 32
    have H : 8 ∣ datasize := by
      simp_all! only [Nat.shiftLeft_eq, Nat.dvd_mul_right, datasize]
    let s' :=
      if lsb inst.opc 1 = 1#1 then
        reg_imm_signed_load inst_str false false datasize
          (if lsb inst.opc 0 = 0#1 then 64 else 32) inst.Rn inst.Rt offset s (H)
      else
        reg_imm_operation inst_str (lsb inst.opc 0) false false false
          datasize regsize inst.Rn inst.Rt offset s (H)
    write_pc ((read_pc s) + 4#64) s'

end LDST
