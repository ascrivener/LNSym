/-
Copyright (c) 2026 The LNSym PVM-recompiler fork contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Arm.State

/-!
# Kernel-only memory lemmas

These replace LNSym's `bv_decide`/`bv_check`-proved memory facts (`Arm.Memory.SeparateProofs`,
`Memory.read_write_bytes_different`, `simp_mem`) for the recompiler proofs. Items 1–4 come from the
memory-templates child's proofs (jam-rs-verified, `lean-isa/probe/MemProbe.lean`).
-/

namespace PVMLemmas

/-! ### Bytes -/

theorem read_mem_write_mem (x a : BitVec 64) (v : BitVec 8) (s : ArmState) :
    read_mem x (write_mem a v s) = if x = a then v else read_mem x s := by
  simp only [read_mem, write_mem, read_store, write_store]

theorem toNat_sub_succ (x a : BitVec 64) :
    (x - (a + 1#64)).toNat = ((x - a).toNat + (2 ^ 64 - 1)) % 2 ^ 64 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt; have := a.isLt
  omega

/-- A write of `n` bytes at `a` leaves byte `x` alone when `x` is at least `n` past `a`
(mod 2^64), i.e. outside the written region. -/
theorem read_mem_write_mem_bytes_ne (n : Nat) (x a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) (h : n ≤ (x - a).toNat) :
    read_mem x (write_mem_bytes n a v s) = read_mem x s := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [write_mem_bytes]
    rw [ih _ _ _ ?_, read_mem_write_mem, if_neg]
    · intro e; subst e; simp at h
    · rw [toNat_sub_succ]; have := (x - a).isLt; omega

/-- Byte `k` of a write of `n` bytes at `a` is byte `k` of the value. -/
theorem read_mem_write_mem_bytes_eq (n k : Nat) (a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) (hk : k < n) (hn : n ≤ 2 ^ 64) :
    read_mem (a + BitVec.ofNat 64 k) (write_mem_bytes n a v s) = v.extractLsb' (8 * k) 8 := by
  induction n generalizing a s k with
  | zero => omega
  | succ n ih =>
    simp only [write_mem_bytes]
    cases k with
    | zero =>
      rw [read_mem_write_mem_bytes_ne, read_mem_write_mem, if_pos (by simp)]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega
    | succ k =>
      have e : a + BitVec.ofNat 64 (k + 1) = (a + 1#64) + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rw [e, ih k (a + 1#64) _ _ (by omega) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      rw [show 8 + (8 * k + j) = 8 * (k + 1) + j by omega]
      simp [show 8 * k + j < n * 8 by omega, show 8 * (k + 1) + j < (n + 1) * 8 by omega]

/-- Little-endian unfolding of a multi-byte read. -/
theorem read_mem_bytes_succ (n : Nat) (a : BitVec 64) (s : ArmState) :
    (read_mem_bytes (n + 1) a s).toNat
      = (read_mem a s).toNat + 256 * (read_mem_bytes n (a + 1#64) s).toNat := by
  simp only [read_mem_bytes, BitVec.toNat_cast, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (read_mem a s).isLt, Nat.shiftLeft_eq]
  omega

theorem read_mem_bytes_one (a : BitVec 64) (s : ArmState) :
    (read_mem_bytes 1 a s).toNat = (read_mem a s).toNat := by
  rw [read_mem_bytes_succ]; simp [read_mem_bytes]

/-! ### A memory write changes nothing but memory -/

theorem r_write_mem (fld : StateField) (a : BitVec 64) (v : BitVec 8) (s : ArmState) :
    r fld (write_mem a v s) = r fld s := r_of_write_mem

theorem fetch_inst_write_mem (x a : BitVec 64) (v : BitVec 8) (s : ArmState) :
    fetch_inst x (write_mem a v s) = fetch_inst x s := fetch_inst_of_write_mem

theorem r_write_mem_bytes (fld : StateField) (n : Nat) (a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) : r fld (write_mem_bytes n a v s) = r fld s := r_of_write_mem_bytes

theorem fetch_inst_write_mem_bytes (x : BitVec 64) (n : Nat) (a : BitVec 64)
    (v : BitVec (n * 8)) (s : ArmState) :
    fetch_inst x (write_mem_bytes n a v s) = fetch_inst x s := fetch_inst_of_write_mem_bytes

theorem read_gpr_write_mem_bytes (wd : Nat) (i : BitVec 5) (n : Nat) (a : BitVec 64)
    (v : BitVec (n * 8)) (s : ArmState) :
    read_gpr wd i (write_mem_bytes n a v s) = read_gpr wd i s := by
  simp only [read_gpr, r_write_mem_bytes]

theorem read_gpr_zr_write_mem_bytes (wd : Nat) (i : BitVec 5) (n : Nat) (a : BitVec 64)
    (v : BitVec (n * 8)) (s : ArmState) :
    read_gpr_zr wd i (write_mem_bytes n a v s) = read_gpr_zr wd i s := by
  simp only [read_gpr_zr, read_gpr, r_write_mem_bytes]

theorem read_pc_write_mem_bytes (n : Nat) (a : BitVec 64) (v : BitVec (n * 8)) (s : ArmState) :
    read_pc (write_mem_bytes n a v s) = read_pc s := by
  simp only [read_pc, r_write_mem_bytes]

theorem read_err_write_mem_bytes (n : Nat) (a : BitVec 64) (v : BitVec (n * 8)) (s : ArmState) :
    read_err (write_mem_bytes n a v s) = read_err s := by
  simp only [read_err, r_write_mem_bytes]

theorem read_flag_write_mem_bytes (f : PFlag) (n : Nat) (a : BitVec 64) (v : BitVec (n * 8))
    (s : ArmState) : read_flag f (write_mem_bytes n a v s) = read_flag f s := by
  simp only [read_flag, r_write_mem_bytes]

/-! ### A register, PC or flag write leaves memory alone -/

theorem read_mem_w (a : BitVec 64) (fld : StateField) (v : state_value fld) (s : ArmState) :
    read_mem a (w fld v s) = read_mem a s := read_mem_of_w

theorem read_mem_bytes_w (n : Nat) (a : BitVec 64) (fld : StateField) (v : state_value fld)
    (s : ArmState) : read_mem_bytes n a (w fld v s) = read_mem_bytes n a s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [read_mem_bytes, ih, read_mem_w]

theorem read_mem_write_pc (a p : BitVec 64) (s : ArmState) :
    read_mem a (write_pc p s) = read_mem a s := read_mem_w a _ _ s

theorem read_mem_write_gpr (a : BitVec 64) (wd : Nat) (i : BitVec 5) (v : BitVec wd)
    (s : ArmState) : read_mem a (write_gpr wd i v s) = read_mem a s := read_mem_w a _ _ s

theorem read_mem_write_gpr_zr (a : BitVec 64) (wd : Nat) (i : BitVec 5) (v : BitVec wd)
    (s : ArmState) : read_mem a (write_gpr_zr wd i v s) = read_mem a s := by
  unfold write_gpr_zr; split <;> first | rfl | exact read_mem_write_gpr a wd i v s

theorem read_mem_write_pstate (a : BitVec 64) (p : PState) (s : ArmState) :
    read_mem a (write_pstate p s) = read_mem a s := by
  simp only [write_pstate, read_mem_w]

theorem read_mem_bytes_write_pc (n : Nat) (a p : BitVec 64) (s : ArmState) :
    read_mem_bytes n a (write_pc p s) = read_mem_bytes n a s := read_mem_bytes_w n a _ _ s

theorem read_mem_bytes_write_gpr (n : Nat) (a : BitVec 64) (wd : Nat) (i : BitVec 5)
    (v : BitVec wd) (s : ArmState) :
    read_mem_bytes n a (write_gpr wd i v s) = read_mem_bytes n a s := read_mem_bytes_w n a _ _ s

end PVMLemmas
