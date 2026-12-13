module

public import Erdos892.PrimeMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A density increment for the potential in a divisibility plan
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Windows

open PeakLP

variable {S : Finset ℕ} {N : ℕ} {δ t : ℝ} {f z : ℕ → ℝ}

private theorem point_bound {u g δ : ℝ} (hg : 0 ≤ g) (hu : g ≤ 1) :
    2*δ*(u*g) ≤ δ^2*u^2 + 1 := by
  nlinarith [sq_nonneg (δ*u-g)]

theorem weighted (hs : ∀ p ∈ S, Nat.Prime p) (hn : period S ∣ N)
    (hd : 0 < δ) (hm : 1 ≤ δ^2 * mean S)
    {g : ℕ → ℝ} (hg : ∀ n, 0 < n → 0 ≤ g n ∧ g n ≤ 1) :
    ∑ n ∈ Icc 1 N, tally S n * g n ≤
      mean S * (∑ n ∈ Icc 1 N, g n) + δ * mean S * N := by
  have he : 2*δ * (∑ n ∈ Icc 1 N, (tally S n - mean S)*g n) ≤
      δ^2 * (∑ n ∈ Icc 1 N, (tally S n - mean S)^2) + N := by
    have hv : ∑ n ∈ Icc 1 N, (2*δ * ((tally S n - mean S)*g n)) ≤
        ∑ n ∈ Icc 1 N, (δ^2 * (tally S n - mean S)^2 + 1) :=
      sum_le_sum fun n hn => point_bound (hg n (mem_Icc.mp hn).1).1 (hg n (mem_Icc.mp hn).1).2
    simpa only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
      Nat.add_sub_cancel] using hv
  have hi := mul_le_mul_of_nonneg_left (variance hs hn) (sq_nonneg δ)
  have hj := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) N)
  have hx : ∑ n ∈ Icc 1 N, (tally S n - mean S)*g n ≤ δ * mean S * N := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
    linarith
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hx
  linarith

theorem prime_step (hf : Plan f z) {p : ℕ} (hp : p.Prime) (hn : p ∣ N)
    (h : t * ↑(N/p:ℕ) ≤ ∑ n ∈ Icc 1 (N/p), z n) :
    t * (N:ℝ) * (1/p) ≤ ∑ n ∈ Icc 1 N, flag p n * (z n - f n) := by
  rw [multiple_sum hp.pos]
  rw [Nat.cast_div_charZero hn] at h
  calc
    _ = t * ((N:ℝ)/p) := by ring
    _ ≤ _ := h
    _ ≤ _ := by
      refine sum_le_sum (fun n hn => ?_)
      have hpos : 0 < n := (mem_Icc.mp hn).1
      have hlt : n < n*p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hpos
      exact le_sub_iff_add_le.mpr (hf.step n (n*p) hpos hlt (dvd_mul_right n p))

theorem increment (hf : Plan f z) (hs : ∀ p ∈ S, Nat.Prime p) (hn : period S ∣ N)
    (hd : 0 < δ) (hm : 1 ≤ δ^2 * mean S)
    (hx : 2*δ*N ≤ ∑ n ∈ Icc 1 N, f n)
    (h : ∀ p ∈ S, t * ↑(N/p:ℕ) ≤ ∑ n ∈ Icc 1 (N/p), z n) :
    (t+δ) * N ≤ ∑ n ∈ Icc 1 N, z n := by
  have hl : t * (N:ℝ) * mean S ≤ ∑ n ∈ Icc 1 N, tally S n * (z n - f n) := by
    rw [mean,mul_sum]
    simp only [tally,sum_mul]
    rw [sum_comm (s := Icc 1 N)]
    exact sum_le_sum fun p hp => prime_step hf (hs p hp) ((period_dvd hp).trans hn) (h p hp)
  have hu := weighted hs hn hd hm (g := fun n => z n - f n) (fun n h => by
    obtain ⟨ha,hb,hc⟩ := hf.box _ h
    exact ⟨sub_nonneg.mpr hb,by linarith⟩)
  rw [sum_sub_distrib] at hu
  have hp : 0 < mean S := pos_of_mul_pos_right (zero_lt_one.trans_le hm) (sq_nonneg δ)
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left hx hp.le]

end PrimitiveGrowth.Windows

end
