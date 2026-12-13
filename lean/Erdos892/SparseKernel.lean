module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A summable majorant stable under multiplicative convolution

Use windows of ratio 16. For the window with index k, we allow a number
of marks proportional to 16^k / ((k+1)(k+2)). The denominator lets the
mass estimate telescope. The convolution argument below will also apply
to products of an arbitrary number of reserved primes.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

noncomputable def kernel (n : ℕ) : ℝ := 1 / (((n:ℝ) + 1) * (n + 2))
noncomputable def cap (n : ℕ) : ℝ := 16 ^ n * kernel n

theorem kernel_pos (n : ℕ) : 0 < kernel n := by unfold kernel; positivity
theorem cap_pos (n : ℕ) : 0 < cap n := mul_pos (by positivity) (kernel_pos n)

theorem kernel_sum (m : ℕ) : ∑ i ∈ range m, kernel i ≤ 1 := by
  have hs : ∀ i : ℕ, kernel i = 1 / ((i:ℝ)+1) - 1 / (↑(i+1:ℕ)+1:ℝ) := by
    intro i
    unfold kernel
    push_cast
    rw [add_assoc]
    norm_num
    field_simp
    ring
  simp_rw [hs]
  rw [sum_range_sub' (fun i : ℕ => 1 / ((i:ℝ)+1))]
  simp only [Nat.cast_zero, zero_add, div_one]
  exact sub_le_self _ (by positivity)

theorem kernel_quad (i j : ℕ) :
    kernel i * kernel j ≤ 2 * (kernel i + kernel j) * kernel (i+j) := by
  unfold kernel
  push_cast
  field_simp
  nlinarith [sq_nonneg ((i:ℝ)-j)]

theorem convolution (n : ℕ) :
    ∑ i ∈ range (n+1), cap i * cap (n-i) ≤ 4 * cap n := by
  calc
    _ ≤ ∑ i ∈ range (n+1), (kernel i + kernel (n-i)) * (2 * cap n) := by
        refine sum_le_sum fun i hi => ?_
        have he : i+(n-i)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
        have hp := kernel_quad i (n-i)
        rw [he] at hp
        unfold cap
        calc
          _ = (16:ℝ)^n * (kernel i * kernel (n-i)) := by
            rw [mul_mul_mul_comm, ← pow_add, he]
          _ ≤ _ := by
            apply (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 16^n)).trans_eq
            ring
    _ ≤ _ := by
        rw [← sum_mul, sum_add_distrib]
        have hr : ∑ i ∈ range (n+1), kernel (n-i) = ∑ i ∈ range (n+1), kernel i := by
          simpa only [Nat.add_sub_cancel] using sum_range_reflect kernel (n+1)
        rw [hr]
        nlinarith [kernel_sum (n+1), cap_pos n]

theorem kernel_decay (n : ℕ) : ((n:ℝ)+1)^2 * cap n ≤ 16^n := by
  unfold cap kernel
  field_simp
  nlinarith [show (0:ℝ) ≤ (16:ℝ)^n by positivity,
    mul_nonneg (show (0:ℝ) ≤ 16^n by positivity) (Nat.cast_nonneg (α := ℝ) n)]

theorem shift (n : ℕ) : 4 * cap n ≤ cap (n+1) := by
  unfold cap kernel
  rw [pow_succ]
  push_cast
  field_simp
  nlinarith [show (0:ℝ) ≤ 16^n by positivity,
    mul_nonneg (show (0:ℝ) ≤ 16^n by positivity) (Nat.cast_nonneg (α := ℝ) n)]

theorem cap_mono : Monotone cap :=
  monotone_nat_of_le_succ fun n => by linarith [shift n, cap_pos n]

theorem cap_le_shift (n h : ℕ) : (h+1:ℝ) * cap n ≤ cap (n+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    linarith [shift (n+h),cap_mono (show n ≤ n+h by omega),cap_pos n]

theorem cap_lb (n : ℕ) : ((n:ℝ)+1) / 2 ≤ cap n := by
  have h := cap_le_shift 0 n
  rw [Nat.zero_add] at h
  have he : cap 0 = 1/2 := by norm_num [cap,kernel]
  rw [he] at h
  linarith

theorem tally {α β : Type*} [DecidableEq α] {I : Finset β}
    {s : Finset α} (blocks : β → Finset α) (m : β → ℝ)
    (hc : ∀ x ∈ s, ∃ i ∈ I, x ∈ blocks i)
    (hm : ∀ i ∈ I, ((blocks i).card:ℝ) ≤ m i) :
    (s.card:ℝ) ≤ ∑ i ∈ I, m i := by
  have hle : s.card ≤ ∑ i ∈ I, (blocks i).card :=
    (card_le_card (show s ⊆ I.biUnion blocks from fun x hx => mem_biUnion.mpr (hc x hx))).trans
      card_biUnion_le
  have h := Nat.cast_le (α := ℝ) |>.mpr hle
  rw [Nat.cast_sum] at h
  exact h.trans (sum_le_sum hm)

end PrimitiveGrowth.Sparse

end
