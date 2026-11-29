/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm.Insts.Common

/-!
# Kernel-only flag lemmas for `CMP` and condition codes

`CMP x, y` sets NZCV from `AddWithCarry x (~~~y) 1`. These characterise Z, C and N = V in closed
form and give `ConditionHolds` for the condition codes the recompiler uses. They replace LNSym's
`bv_decide`-proved flag lemmas. Proofs come from the ALU-templates child (jam-rs-verified,
`lean-isa/RecompArm64/Insts.lean`), ported off Mathlib's `norm_num`/`split_ifs`.
-/

namespace PVMLemmas

theorem cmp_result (x y : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 65 x + BitVec.setWidth 65 (~~~y) + 1#65) =
      x - y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

theorem sw1 : BitVec.setWidth 65 1#1 = 1#65 := by decide

theorem cmp_z (x y : BitVec 64) : (AddWithCarry x (~~~y) 1#1).2.z = if x = y then 1#1 else 0#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd]
  simp only [sw1, cmp_result]
  by_cases h : x = y
  · subst h; simp
  · have : x - y ≠ BitVec.zero 64 := by
      intro e; apply h
      have := congrArg (· + y) e
      simp only [BitVec.sub_add_cancel] at this
      simpa using this
    simp only [h, ite_false]
    rw [if_neg this]

theorem cmp_c (x y : BitVec 64) : (AddWithCarry x (~~~y) 1#1).2.c = if x.ult y then 0#1 else 1#1 := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd]
  simp only [sw1, cmp_result]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.toNat < y.toNat
  · have e : BitVec.setWidth 65 (x - y) =
        BitVec.setWidth 65 x + BitVec.setWidth 65 (~~~y) + 1#65 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
        BitVec.toNat_ofNat]
      omega
    simp [e, BitVec.ult, h]
  · have e : BitVec.setWidth 65 (x - y) ≠
        BitVec.setWidth 65 x + BitVec.setWidth 65 (~~~y) + 1#65 := by
      intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub,
        BitVec.toNat_ofNat] at this
      omega
    simp [e, BitVec.ult, h]

theorem cond_eq (s : ArmState) : ConditionHolds 0b0000#4 s = decide (read_flag .Z s = 1#1) := by
  simp [ConditionHolds]
theorem cond_ne (s : ArmState) : ConditionHolds 0b0001#4 s = !decide (read_flag .Z s = 1#1) := by
  have : (1#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]
theorem cond_cc (s : ArmState) : ConditionHolds 0b0011#4 s = !decide (read_flag .C s = 1#1) := by
  have : (3#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]


/-! ## Signed comparison: N and V after `CMP` -/


theorem not_toInt (y : BitVec 64) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_not, BitVec.toInt_eq_toNat_cond y, Int.bmod_def]
  have := y.isLt
  split <;> split <;> omega

theorem cmp_v_zero (x y : BitVec 64) :
    (BitVec.signExtend 65 (x - y) = BitVec.signExtend 65 x + BitVec.signExtend 65 (~~~y) + 1#65) ↔
      Int.bmod (x.toInt - y.toInt) (2 ^ 64) = x.toInt - y.toInt := by
  rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_add,
    BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_one (by omega), not_toInt,
    BitVec.toInt_sub]
  have h1 := BitVec.toInt_lt (x := x); have h2 := BitVec.le_toInt x
  have h3 := BitVec.toInt_lt (x := y); have h4 := BitVec.le_toInt y
  simp only [Int.bmod_def] at *
  constructor <;> intro h <;> (repeat' split at *) <;> omega

theorem sign_bit (v : BitVec 64) :
    BitVec.extractLsb' (64 - 1) 1 v = if v.toInt < 0 then 1#1 else 0#1 := by
  have := v.isLt
  have hn := BitVec.toInt_neg_iff (x := v)
  rw [← BitVec.toNat_inj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  by_cases h : v.toInt < 0
  · rw [if_pos h]; have := hn.1 h; simp; omega
  · rw [if_neg h]; have : ¬ _ := fun e => h (hn.2 e); simp; omega

theorem bv1_one_ne_zero : ((1#1 : BitVec 1) = 0#1) = False := by decide
theorem bv1_zero_ne_one : ((0#1 : BitVec 1) = 1#1) = False := by decide

theorem cmp_nv (x y : BitVec 64) :
    ((AddWithCarry x (~~~y) 1#1).2.n = (AddWithCarry x (~~~y) 1#1).2.v) ↔ ¬ x.slt y := by
  simp only [AddWithCarry, make_pstate, BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd, sw1,
    cmp_result, BitVec.lsb, sign_bit, BitVec.toInt_sub]
  have hv := cmp_v_zero x y
  have h1 := BitVec.toInt_lt (x := x); have h2 := BitVec.le_toInt x
  have h3 := BitVec.toInt_lt (x := y); have h4 := BitVec.le_toInt y
  simp only [BitVec.slt, decide_eq_true_eq]
  by_cases hc : BitVec.signExtend 65 (x - y) =
      BitVec.signExtend 65 x + BitVec.signExtend 65 (~~~y) + 1#65
  · rw [if_pos hc]; have := hv.1 hc
    simp only [Int.bmod_def] at *
    (repeat' split at *) <;>
      simp only [bv1_one_ne_zero, bv1_zero_ne_one, false_iff, true_iff, Decidable.not_not] <;>
      omega
  · rw [if_neg hc]; have : ¬ _ := fun h => hc (hv.2 h)
    simp only [Int.bmod_def] at *
    (repeat' split at *) <;>
      simp only [bv1_one_ne_zero, bv1_zero_ne_one, false_iff, true_iff, Decidable.not_not] <;>
      omega

theorem cond_cs (s : ArmState) : ConditionHolds 0b0010#4 s = decide (read_flag .C s = 1#1) := by
  have : (2#4 : BitVec 4).lsb 0 = 0#1 := by decide
  simp [ConditionHolds, this]
theorem cond_ge (s : ArmState) : ConditionHolds 0b1010#4 s =
    decide (read_flag .N s = read_flag .V s) := by
  have : (10#4 : BitVec 4).lsb 0 = 0#1 := by decide
  simp [ConditionHolds, this]
theorem cond_lt (s : ArmState) : ConditionHolds 0b1011#4 s =
    !decide (read_flag .N s = read_flag .V s) := by
  have : (11#4 : BitVec 4).lsb 0 = 1#1 := by decide
  simp [ConditionHolds, this]

/-- The flags of `s` are those of `CMP x, y`. -/
def CmpFlags (s : ArmState) (x y : BitVec 64) : Prop :=
  read_flag .N s = (AddWithCarry x (~~~y) 1#1).2.n ∧ read_flag .Z s = (AddWithCarry x (~~~y) 1#1).2.z ∧
  read_flag .C s = (AddWithCarry x (~~~y) 1#1).2.c ∧ read_flag .V s = (AddWithCarry x (~~~y) 1#1).2.v

theorem cmpFlags_ult {s : ArmState} {x y : BitVec 64} (h : CmpFlags s x y) :
    decide (read_flag .C s = 1#1) = !x.ult y := by
  rw [h.2.2.1, cmp_c]; by_cases hu : x.ult y <;> simp [hu]

theorem cmpFlags_slt {s : ArmState} {x y : BitVec 64} (h : CmpFlags s x y) :
    decide (read_flag .N s = read_flag .V s) = !x.slt y := by
  rw [h.1, h.2.2.2]
  by_cases hs : x.slt y
  · simp only [hs, Bool.not_true, decide_eq_false_iff_not]; exact fun e => (cmp_nv x y).1 e hs
  · simp only [hs, Bool.not_false, decide_eq_true_eq]; exact (cmp_nv x y).2 (by simp [hs])



end PVMLemmas
