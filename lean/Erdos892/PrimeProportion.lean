module

public import Erdos892.IntervalPrimes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform multiplicative increase of the prime counting function
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

open Filter Real

theorem gap_log (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ)*log 4 / 3 ≤
      log n + ((2*n).sqrt:ℝ) * log (2*n) + (gap n:ℝ) * log (2*n) := by
  have hp : 0 < n := by omega
  have hu := (Nat.four_pow_lt_mul_centralBinom n hn).le.trans
    (Nat.mul_le_mul_left n (central_bound n (by omega)))
  have ht : (4:ℝ)^n ≤ (n:ℝ) *
      ((2*(n:ℝ))^(2*n).sqrt * 4^(2*n/3) * (2*n)^gap n) := by exact_mod_cast hu
  have hh := log_le_log (by positivity) ht
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at hh
  have h3 : ((2*n/3:ℕ):ℝ) ≤ 2*(n:ℝ)/3 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (m := 2*n) (n := 3) (α := ℝ))
  linarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ log 4 by positivity)]

theorem log_error :
    ∀ᶠ n : ℕ in atTop, log n + ((2*n).sqrt:ℝ) * log (2*n) ≤ (n:ℝ)*log 4 / 6 := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have ho := ht.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).def
    (show 0 < log 4 / 24 by positivity))
  filter_upwards [ho,eventually_ge_atTop 1] with n h hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1:ℝ) ≤ 2*n := by linarith
  have hlog := log_nonneg hs
  rw [← sqrt_eq_rpow,norm_of_nonneg hlog,norm_of_nonneg (sqrt_nonneg _)] at h
  have h1 : (1:ℝ) ≤ √(2*n) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h2 : ((2*n).sqrt:ℝ) ≤ √(2*n) := by
    rw [le_sqrt (by positivity) (by linarith),sq]
    exact_mod_cast Nat.sqrt_le (2*n)
  calc
    _ ≤ log (2*n) + √(2*n) * log (2*n) :=
      add_le_add (log_le_log (by linarith) (by linarith))
        (mul_le_mul_of_nonneg_right h2 hlog)
    _ ≤ 2 * √(2*n) * log (2*n) := by nlinarith
    _ ≤ 2 * √(2*n) * (log 4 / 24 * √(2*n)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (n:ℝ)*log 4 / 6 := by
      rw [show 2 * √(2*n) * (log 4 / 24 * √(2*n)) =
        (√(2*n))^2 * log 4 / 12 by ring, sq_sqrt (by linarith)]
      ring

theorem eventually_gap :
    ∀ᶠ n : ℕ in atTop, n.primeCounting ≤ 24 * gap n := by
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show 0 < log 4 by positivity))
  filter_upwards [hu,log_error,eventually_ge_atTop 4] with n h hh hn
  rw [Nat.floor_natCast] at h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hl : (0:ℝ) < log n := log_pos (by linarith)
  have h2 : log (2*n) ≤ 2*log n := by
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num) hn']
  have h3 : (n:ℝ)*log 4 / 6 ≤ (gap n:ℝ) * (2*log n) := by
    exact le_trans (by linarith [gap_log n hn] : (n:ℝ)*log 4 / 6 ≤
      (gap n:ℝ)*log (2*n)) (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (n.primeCounting:ℝ) ≤ 24 * gap n := by
    apply le_of_mul_le_mul_right _ hl
    linarith [(le_div_iff₀ hl).mp h]
  exact_mod_cast h4

theorem prime_proportion :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → n.primeCounting ≤ k * gap n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_gap
  refine ⟨N+24,by omega,fun n hn => ?_⟩
  by_cases he : N ≤ n
  · exact (hN _ he).trans (Nat.mul_le_mul_right _ (by omega))
  have hl : n.primeCounting ≤ n+1 := Nat.count_le Nat.Prime
  exact (show n.primeCounting ≤ N+24 by omega).trans (Nat.le_mul_of_pos_right _ (gap_pos hn))

end PrimitiveGrowth.Flow.Caps

end
