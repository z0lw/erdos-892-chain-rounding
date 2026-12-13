module

public import Erdos892.PrimeStretch
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform positive proportion of primes in the upper half
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

open Nat

/-- Number of primes in (n,2n]. -/
def gap (n : ℕ) : ℕ := (2*n).primeCounting - n.primeCounting

theorem gap_card (n : ℕ) : #((2*n).primesLE \ n.primesLE) = gap n := by
  rw [card_sdiff_of_subset (primesLE_mono (by omega : n ≤ 2*n)),
    primesLE_card_eq_primeCounting,primesLE_card_eq_primeCounting,gap]

theorem gap_pos {n : ℕ} (h : 0 < n) : 0 < gap n := by
  obtain ⟨p,hp,hn,hu⟩ := Nat.exists_prime_lt_and_le_two_mul n h.ne'
  rw [← gap_card]
  exact card_pos.mpr ⟨p,mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨hu,hp⟩,fun he =>
    hn.not_ge (mem_primesLE.mp he).1⟩⟩

/-- Factor by factor bound for the central binomial coefficient. The first
factor covers large prime powers, the second is paid by a primorial, and the
last records how many primes actually lie above n. -/
theorem binom_factor {n p : ℕ} (hn : 2 < n) (hp : p ≤ 2*n) :
    p ^ (centralBinom n).factorization p ≤
      (if p ∈ Icc 1 (2*n).sqrt then 2*n else 1) *
      (if p ∈ (2*n/3).primesLE then p else 1) *
      (if p ∈ (2*n).primesLE \ n.primesLE then 2*n else 1) := by
  have ha : 1 ≤ (if p ∈ Icc 1 (2*n).sqrt then 2*n else 1) := by split <;> omega
  have hb : 1 ≤ (if p ∈ (2*n/3).primesLE then p else 1) := by
    split
    · rename_i h
      exact (mem_primesLE.mp h).2.one_lt.le
    · exact le_rfl
  have hc : 1 ≤ (if p ∈ (2*n).primesLE \ n.primesLE then 2*n else 1) := by split <;> omega
  have hpow : p ^ (centralBinom n).factorization p ≤ 2*n :=
    pow_factorization_choose_le (by omega)
  by_cases h : Nat.Prime p
  · by_cases hx : n < p
    · have hh : p ∈ (2*n).primesLE \ n.primesLE := mem_sdiff.mpr
        ⟨mem_primesLE.mpr ⟨hp,h⟩,fun hm => hx.not_ge (mem_primesLE.mp hm).1⟩
      rw [ite_eq_left hh]
      exact hpow.trans (le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le ha hb))
    by_cases hs : p ≤ (2*n).sqrt
    · rw [ite_eq_left (mem_Icc.mpr ⟨h.one_lt.le,hs⟩)]
      exact (hpow.trans (le_mul_of_one_le_right' hb)).trans (le_mul_of_one_le_right' hc)
    by_cases hu : p ≤ 2*n/3
    · rw [ite_eq_left (mem_primesLE.mpr ⟨hu,h⟩)]
      have he : (centralBinom n).factorization p ≤ 1 :=
        factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hs))
      exact ((pow_right_mono₀ h.one_lt.le he).trans_eq (pow_one p)).trans
        ((le_mul_of_one_le_left' ha).trans (le_mul_of_one_le_right' hc))
    rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega) (by omega),pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc
  · rw [factorization_eq_zero_of_not_prime _ h,pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc

theorem central_bound (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2*n)^(2*n).sqrt * 4^(2*n/3) * (2*n)^gap n := by
  have ha : Icc 1 (2*n).sqrt ⊆ range (2*n+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hp).2.trans (Nat.sqrt_le_self _)))
  have hb : (2*n/3).primesLE ⊆ range (2*n+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le ((mem_primesLE.mp hp).1.trans (Nat.div_le_self _ _)))
  have hc : (2*n).primesLE \ n.primesLE ⊆ range (2*n+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_primesLE.mp (mem_sdiff.mp hp).1).1)
  have h := prod_le_prod (s := range (2*n+1))
    (fun p hp => binom_factor hn (Nat.le_of_lt_succ (mem_range.mp hp)))
  rw [prod_pow_factorization_centralBinom,prod_mul_distrib,prod_mul_distrib,
    prod_ite_mem,prod_ite_mem,prod_ite_mem,inter_eq_right.mpr ha,inter_eq_right.mpr hb,
    inter_eq_right.mpr hc,prod_const,prod_const,Nat.card_Icc,Nat.add_sub_cancel,
    gap_card,← primorial_eq_prod_primesLE] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow _)))

end PrimitiveGrowth.Flow.Caps

end
