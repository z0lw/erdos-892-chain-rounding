module

public import Erdos892.PrimeWalk
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed stretch that at least doubles the prime count
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

open Filter Real

private theorem eventually_double :
    ∀ᶠ n : ℕ in atTop, 2 * n.primeCounting ≤ (16*n).primeCounting := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show 0 < log 2 by positivity))
  filter_upwards [ht,eventually_ge_atTop 16] with n h hn
  rw [Nat.floor_natCast] at h
  have h4 : log 4 = 2 * log 2 := by
    simpa only [show (2:ℝ)^2=4 by norm_num,Nat.cast_ofNat] using log_pow (2:ℝ) 2
  have h1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hp := log_pos h1
  have hl := Chebyshev.pi_ge_of_four_le (show 4 ≤ 16*n by omega)
  have h16 : (16:ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hl
  have hi : log (16*(n:ℝ)) ≤ 2 * log n := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (show (0:ℝ) < 16 by norm_num) h16]
  have hj : 0 < log (16*(n:ℝ)) := log_pos (by linarith)
  have hh : 2 * (n.primeCounting:ℝ) ≤ (↑(16*n).primeCounting : ℝ) := by
    calc
      _ ≤ 2 * ((log 4 + log 2) * n / log n) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ 16*n*log 2 / (2*log n) := by
        rw [h4,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show 0 ≤ log 2 * n * log n by positivity]
      _ ≤ 16*n*log 2 / log (16*(n:ℝ)) := div_le_div_of_nonneg_left (by positivity) hj hi
      _ ≤ _ := hl
  exact_mod_cast hh

/-- A single dyadic dilation works all the way down to the first prime. -/
theorem prime_double :
    ∃ m : ℕ, ∀ n : ℕ, 0 < n → 2 * n.primeCounting ≤ ((2^m)*n).primeCounting := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_double
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (16*(N+1)) (by decide : 1 < (2:ℕ))
  refine ⟨m,fun n hn => ?_⟩
  have hn' : N+1 ≤ (N+1)*n := Nat.le_mul_of_pos_right _ hn
  calc
    _ ≤ 2 * ((N+1)*n).primeCounting :=
      Nat.mul_le_mul_left _ (Nat.monotone_primeCounting (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    _ ≤ (16*((N+1)*n)).primeCounting := hN _ (by omega)
    _ ≤ _ := Nat.monotone_primeCounting (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hm.le)

noncomputable abbrev primeAt (i : ℕ) := Nat.nth Nat.Prime i

theorem primeAt_strict : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

theorem primeAt_range {p : ℕ} (hp : p.Prime) : ∃ i, primeAt i = p :=
  ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩

/-- The first 2(i+1) primes fit below a fixed multiple of prime i. -/
theorem prime_pair :
    ∃ m : ℕ, ∀ i, primeAt (2*i+1) ≤ 2^m * primeAt i := by
  obtain ⟨m,hm⟩ := prime_double
  refine ⟨m,fun i => ?_⟩
  have hc : (primeAt i).primeCounting = i+1 := by
    rw [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,ite_eq_left (primeAt_prime i)]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq i)
  have h := hm _ (primeAt_prime i).pos
  rw [hc] at h
  by_contra! hh
  have hl := Nat.monotone_primeCounting' (show 2^m * primeAt i + 1 ≤ primeAt (2*i+1) from hh)
  rw [show (primeAt (2*i+1)).primeCounting' = 2*i+1 from Nat.primeCounting'_nth_eq _] at hl
  exact (not_le_of_gt (by omega : 2*i+1 < 2*(i+1))) (h.trans hl)

end PrimitiveGrowth.Flow.Caps

end
