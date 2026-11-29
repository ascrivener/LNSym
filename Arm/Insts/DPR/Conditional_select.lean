/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Shilpi Goel
-/
-- CSEL, CSINC, CSINV, CSNEG: 32- and 64-bit versions

import Arm.Decode
import Arm.State
import Arm.Insts.Common
import Arm.BitVec
import Arm.Insts.CosimM

namespace DPR

open BitVec

@[state_simp_rules]
def exec_conditional_select (inst : Conditional_select_cls) (s : ArmState) : ArmState :=
    let datasize := if inst.sf = 1#1 then 64 else 32
    let (unimplemented, result) :=
      -- Arm ARM: S = 1 or op2<1> = 1 is UNDEFINED. Otherwise
      -- else_inv = op, else_inc = op2<0>:
      -- CSEL (0,00), CSINC (0,01), CSINV (1,00), CSNEG (1,01).
      if inst.S = 0b0#1 ∧ lsb inst.op2 1 = 0b0#1 then
        (false,
          if ConditionHolds inst.cond s then
            read_gpr_zr datasize inst.Rn s
          else
            let r := read_gpr_zr datasize inst.Rm s
            let r := if inst.op = 0b1#1 then ~~~r else r
            if lsb inst.op2 0 = 0b1#1 then r + 1#datasize else r)
      else
        (true, BitVec.ofNat datasize 0)
    -- State Updates
    if unimplemented then
      write_err
        (StateError.Unimplemented
          s!"Unsupported DPR.Conditional_select_cls {inst} encountered in exec_inst!")
      s
    else
      let s            := write_pc ((read_pc s) + 4#64) s
      let s            := write_gpr_zr datasize inst.Rd result s
      s

/-- Generate random instructions of the DPR.Conditional_select class. -/
def Conditional_select_cls.rand : Cosim.CosimM (Option (BitVec 32)) := do
  let inst : Conditional_select_cls :=
    { sf    := ← BitVec.rand 1,
      op    := ← BitVec.rand 1,
      S     := ← pure 0#1,
      Rm    := ← GPRIndex.rand,
      cond  := ← BitVec.rand 4,
      op2   := ← (do pure (0b0#1 ++ (← BitVec.rand 1))),
      Rn    := ← GPRIndex.rand,
      Rd    := ← GPRIndex.rand }
  pure (some (inst.toBitVec32))

----------------------------------------------------------------------

end DPR
