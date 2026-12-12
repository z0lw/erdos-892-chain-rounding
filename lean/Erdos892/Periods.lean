module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrepancy of a periodic allocation

For each rank take f to be the zero-one indicator of its positions.
The bounds also apply to the union of the marked positions in a period.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.RankLabels

/-- Number of marked positions in an interval of length n starting at s. -/
def hits (f : ℕ → ℕ) (s n : ℕ) : ℕ :=
  ∑ i ∈ range n, f (s+i)

private theorem hits_add (f : ℕ → ℕ) (s n m : ℕ) :
    hits f s (n+m) = hits f s n + hits f (s+n) m := by
  simp only [hits, sum_range_add, add_assoc]

private theorem hits_le {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) (s n : ℕ) :
    hits f s n ≤ n := by
  unfold hits
  calc
    _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum fun i _ => hf (s+i)
    _ = n := by simp

private theorem cycle {f : ℕ → ℕ} {N : ℕ} (hp : ∀ i, f (i+N) = f i) (s : ℕ) :
    hits f s N = hits f 0 N := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have eq : hits f s (N+1) = hits f s (1+N) := by rw [Nat.add_comm N]
    rw [hits_add, hits_add f s 1 N] at eq
    have h : hits f (s+N) 1 = hits f s 1 := by simp [hits, hp]
    rw [h, add_comm (hits f s 1)] at eq
    exact (Nat.add_right_cancel eq).symm.trans ih

private theorem cycles {f : ℕ → ℕ} {N : ℕ} (hp : ∀ i, f (i+N) = f i) (s q : ℕ) :
    hits f s (q*N) = q*hits f 0 N := by
  induction q with
  | zero => simp [hits]
  | succ q ih =>
    rw [Nat.succ_mul, hits_add, ih, cycle hp (s+q*N), Nat.succ_mul]

/-- The discrepancy is at most one period, after clearing denominators. -/
theorem periodic_counts {f : ℕ → ℕ} {N : ℕ}
    (hN : 0 < N) (hf : ∀ i, f i ≤ 1) (hp : ∀ i, f (i+N) = f i) (s n : ℕ) :
    n*hits f 0 N ≤ N*hits f s n + N*N ∧
    N*hits f s n ≤ n*hits f 0 N + N*N := by
  have h (q r : ℕ) (hr : r < N) :
      (q*N+r)*hits f 0 N ≤ N*hits f s (q*N+r) + N*N ∧
      N*hits f s (q*N+r) ≤ (q*N+r)*hits f 0 N + N*N := by
    rw [hits_add, cycles hp]
    have h₁ := Nat.mul_le_mul hr.le (hits_le hf 0 N)
    have h₂ := Nat.mul_le_mul_left N ((hits_le hf (s+q*N) r).trans hr.le)
    constructor <;> nlinarith
  have hb := h (n/N) (n%N) (Nat.mod_lt n hN)
  rw [show n/N*N+n%N=n by rw [Nat.mul_comm, Nat.div_add_mod]] at hb
  exact hb

/-- Real version, valid also for a segment shorter than a period. -/
theorem periodic_interval {f : ℕ → ℕ} {N : ℕ}
    (hN : 0 < N) (hf : ∀ i, f i ≤ 1) (hp : ∀ i, f (i+N) = f i) (s n : ℕ) :
    (hits f 0 N : ℝ) / N * n - N ≤ hits f s n ∧
    (hits f s n : ℝ) ≤ (hits f 0 N : ℝ) / N * n + N := by
  obtain ⟨h₁,h₂⟩ := periodic_counts hN hf hp s n
  have hP : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (n : ℝ) * hits f 0 N ≤ (N : ℝ) * hits f s n + (N : ℝ)*N := by
    exact_mod_cast h₁
  have hhi : (N : ℝ) * hits f s n ≤ (n : ℝ) * hits f 0 N + (N : ℝ)*N := by
    exact_mod_cast h₂
  rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hP,
      ← sub_le_iff_le_add, le_div_iff₀ hP]
  constructor <;> nlinarith

private theorem abel (h v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, h i * v i) =
      (∑ i ∈ range n, (∑ j ∈ range (i+1), h j) * (v i - v (i+1))) +
        (∑ i ∈ range n, h i) * v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (∑ j ∈ range (i+1), h j) *
      (v i - v (i+1))), sum_range_succ h]
    ring

/-- An upper discrepancy bound survives weighting by decreasing reciprocals.
    Only partial sums through n matter. -/
theorem weighted_prefix {g v : ℕ → ℝ} {ρ B : ℝ} {n : ℕ}
    (hv : Antitone v) (hp : 0 ≤ v n)
    (hs : ∀ k ≤ n, (∑ i ∈ range k, g i) ≤ ρ * k + B) :
    (∑ i ∈ range n, g i * v i) ≤ ρ * (∑ i ∈ range n, v i) + B * v 0 := by
  have H (k : ℕ) (hk : k ≤ n) : (∑ i ∈ range k, (g i - ρ)) ≤ B := by
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith [hs k hk]
  have hd : (∑ i ∈ range n, (g i - ρ) * v i) ≤ B * v 0 := by
    rw [abel (fun i => g i - ρ)]
    calc
      _ ≤ (∑ i ∈ range n, B * (v i - v (i+1))) + B * v n := by
        refine add_le_add (sum_le_sum fun i hi => ?_) (mul_le_mul_of_nonneg_right
          (H n le_rfl) hp)
        exact mul_le_mul_of_nonneg_right (H (i+1) (mem_range.mp hi))
          (sub_nonneg.mpr (hv (Nat.le_succ i)))
      _ = B * v 0 := by rw [← mul_sum, sum_range_sub']; ring
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hd
  exact sub_le_iff_le_add'.mp hd

/-- In a prime pool use v i = 1 / qᵢ, continued constantly after its last term. -/
theorem periodic_weighted {f : ℕ → ℕ} {N : ℕ}
    (hN : 0 < N) (hf : ∀ i, f i ≤ 1) (hp : ∀ i, f (i+N) = f i)
    (s n : ℕ) {v : ℕ → ℝ} (hv : Antitone v) (hv' : 0 ≤ v n) :
    (∑ i ∈ range n, (f (s+i) : ℝ) * v i) ≤
      (hits f 0 N : ℝ) / N * (∑ i ∈ range n, v i) + N * v 0 := by
  refine weighted_prefix hv hv' (fun k _ => ?_)
  simpa only [hits, Nat.cast_sum] using (periodic_interval hN hf hp s k).2

end PrimitiveGrowth.RankLabels
