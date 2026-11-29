/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm.Insts.DPI.Bitfield

/-!
# Closed forms for the sign/zero-extend aliases of SBFM/UBFM

`simp` through `DPI.exec_bitfield` builds proof terms the kernel rejects with "deep recursion"
(reported by the ALU-templates child). These lemmas give SXTB/SXTH/SXTW (64-bit SBFM) and
UXTB/UXTH (32-bit UBFM) in closed form. Each proof evaluates the concrete bit masks once by `decide`
(cheap), matches `exec_bitfield` against an unsimplified result by `rfl`, and closes with a bitwise
argument.
-/

namespace PVMLemmas

open BitVec

theorem read_pc_write_gpr_zr (wd : Nat) (d : BitVec 5) (v : BitVec wd) (s : ArmState) :
    read_pc (write_gpr_zr wd d v s) = read_pc s := by
  unfold write_gpr_zr; split <;> simp [read_pc, write_gpr, r_of_w_different]

theorem ror_zero (x : BitVec n) : x.ror 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.ror, hj]

/-! ### SBFM, 64-bit, `immr = 0`: SXTB/SXTH/SXTW -/

/-- SBFM's result for `immr = 0`, mask `m` and `imms = k`, unsimplified. -/
def sbfmRaw (src m : BitVec 64) (k : Nat) : BitVec 64 :=
  (BitVec.cast (by omega) (replicate 64 (src.lsb k)) &&& ~~~m) |||
    (((BitVec.zero 64 &&& ~~~m) ||| (src.ror 0 &&& m)) &&& m)

theorem exec_sbfm64_raw (d n : BitVec 5) (k : BitVec 6) (m : BitVec 64) (s : ArmState)
    (hm : decode_bit_masks 1#1 k 0#6 false 64 = some (m, m)) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := k, Rn := n, Rd := d } s
      = write_pc (read_pc (write_gpr_zr 64 d (sbfmRaw (read_gpr_zr 64 n s) m k.toNat) s) + 4#64)
          (write_gpr_zr 64 d (sbfmRaw (read_gpr_zr 64 n s) m k.toNat) s) := by
  have hm' : decode_bit_masks 1#1 k 0#6 false (if (1#1 : BitVec 1) = 1#1 then 64 else 32)
      = some ((m : BitVec 64), (m : BitVec 64)) := hm
  unfold DPI.exec_bitfield
  simp only [hm']
  rfl

theorem sbfmRaw_eq (x : BitVec 64) (k : Nat) :
    sbfmRaw x ((allOnes (k + 1)).setWidth 64) k = (x.setWidth (k + 1)).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [sbfmRaw, ror_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_cast, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_replicate, BitVec.msb_setWidth'', BitVec.lsb, BitVec.getLsbD_extractLsb']
  by_cases hik : i < k + 1 <;> simp [hik, hi, BitVec.zero, Nat.mod_one]

theorem exec_sbfm64_ext (d n : BitVec 5) (k : Nat) (s : ArmState) (hk : k < 64)
    (hm : decode_bit_masks 1#1 (BitVec.ofNat 6 k) 0#6 false 64
      = some ((allOnes (k + 1)).setWidth 64, (allOnes (k + 1)).setWidth 64)) :
    DPI.exec_bitfield
        { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := BitVec.ofNat 6 k, Rn := n, Rd := d } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 64 d (((read_gpr_zr 64 n s).setWidth (k + 1)).signExtend 64) s) := by
  rw [exec_sbfm64_raw d n _ _ s hm, read_pc_write_gpr_zr]
  have hk' : (BitVec.ofNat 6 k).toNat = k := by simp; omega
  rw [hk', sbfmRaw_eq]

/-- `SXTB Xd, Wn` (`SBFM Xd, Xn, #0, #7`). -/
theorem exec_sxtb (d n : BitVec 5) (s : ArmState) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := 7#6, Rn := n, Rd := d } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 64 d (((read_gpr_zr 64 n s).setWidth 8).signExtend 64) s) :=
  exec_sbfm64_ext d n 7 s (by decide) (by decide)

/-- `SXTH Xd, Wn` (`SBFM Xd, Xn, #0, #15`). -/
theorem exec_sxth (d n : BitVec 5) (s : ArmState) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := 15#6, Rn := n, Rd := d } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 64 d (((read_gpr_zr 64 n s).setWidth 16).signExtend 64) s) :=
  exec_sbfm64_ext d n 15 s (by decide) (by decide)

/-- `SXTW Xd, Wn` (`SBFM Xd, Xn, #0, #31`). -/
theorem exec_sxtw (d n : BitVec 5) (s : ArmState) :
    DPI.exec_bitfield { sf := 1#1, opc := 0b00#2, N := 1#1, immr := 0#6, imms := 31#6, Rn := n, Rd := d } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 64 d (((read_gpr_zr 64 n s).setWidth 32).signExtend 64) s) :=
  exec_sbfm64_ext d n 31 s (by decide) (by decide)

/-! ### UBFM, 32-bit, `immr = 0`: UXTB/UXTH -/

/-- UBFM's result for `immr = 0` and mask `m` (32-bit), unsimplified. -/
def ubfmRaw (src m : BitVec 32) : BitVec 32 :=
  (BitVec.zero 32 &&& ~~~m) ||| (((BitVec.zero 32 &&& ~~~m) ||| (src.ror 0 &&& m)) &&& m)

theorem exec_ubfm32_raw (d n : BitVec 5) (k : BitVec 6) (m : BitVec 32) (s : ArmState)
    (hk5 : k.lsb 5 = 0#1)
    (hm : decode_bit_masks 0#1 k 0#6 false 32 = some (m, m)) :
    DPI.exec_bitfield { sf := 0#1, opc := 0b10#2, N := 0#1, immr := 0#6, imms := k, Rn := n, Rd := d } s
      = write_pc (read_pc (write_gpr_zr 32 d (ubfmRaw (read_gpr_zr 32 n s) m) s) + 4#64)
          (write_gpr_zr 32 d (ubfmRaw (read_gpr_zr 32 n s) m) s) := by
  have hm' : decode_bit_masks 0#1 k 0#6 false (if (0#1 : BitVec 1) = 1#1 then 64 else 32)
      = some ((m : BitVec 32), (m : BitVec 32)) := hm
  unfold DPI.exec_bitfield
  simp only [hm', hk5]
  rfl

theorem ubfmRaw_eq (x : BitVec 32) (k : Nat) :
    ubfmRaw x ((allOnes (k + 1)).setWidth 32) = (x.setWidth (k + 1)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ubfmRaw, ror_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hik : i < k + 1 <;> simp [hik, hi, BitVec.zero]

theorem exec_ubfm32_ext (d n : BitVec 5) (k : Nat) (s : ArmState)
    (hk5 : (BitVec.ofNat 6 k).lsb 5 = 0#1)
    (hm : decode_bit_masks 0#1 (BitVec.ofNat 6 k) 0#6 false 32
      = some ((allOnes (k + 1)).setWidth 32, (allOnes (k + 1)).setWidth 32)) :
    DPI.exec_bitfield
        { sf := 0#1, opc := 0b10#2, N := 0#1, immr := 0#6, imms := BitVec.ofNat 6 k, Rn := n, Rd := d } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 32 d (((read_gpr_zr 32 n s).setWidth (k + 1)).setWidth 32) s) := by
  rw [exec_ubfm32_raw d n _ _ s hk5 hm, read_pc_write_gpr_zr, ubfmRaw_eq]

/-- `UXTB Wd, Wn` (`UBFM Wd, Wn, #0, #7`); `write_gpr_zr 32` zero-extends into `Xd`. -/
theorem exec_uxtb (d n : BitVec 5) (s : ArmState) :
    DPI.exec_bitfield { sf := 0#1, opc := 0b10#2, N := 0#1, immr := 0#6, imms := 7#6, Rn := n, Rd := d } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 32 d (((read_gpr_zr 32 n s).setWidth 8).setWidth 32) s) :=
  exec_ubfm32_ext d n 7 s (by decide) (by decide)

/-- `UXTH Wd, Wn` (`UBFM Wd, Wn, #0, #15`). -/
theorem exec_uxth (d n : BitVec 5) (s : ArmState) :
    DPI.exec_bitfield { sf := 0#1, opc := 0b10#2, N := 0#1, immr := 0#6, imms := 15#6, Rn := n, Rd := d } s
      = write_pc (read_pc s + 4#64)
          (write_gpr_zr 32 d (((read_gpr_zr 32 n s).setWidth 16).setWidth 32) s) :=
  exec_ubfm32_ext d n 15 s (by decide) (by decide)

end PVMLemmas
