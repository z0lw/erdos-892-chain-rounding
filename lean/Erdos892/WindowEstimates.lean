module

public import Erdos892.SparseClosure
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting primes by height

The height of a positive integer is its integer base-16 logarithm.
We need only a dyadic upper bound for primes, including one for a
subset with a common lower height, and a reciprocal bound in each window.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def height (n : ℕ) := Nat.log 16 n

theorem height_mono : Monotone height := Nat.log_monotone

theorem lo {n : ℕ} (hn : 0 < n) : 16 ^ height n ≤ n :=
  Nat.pow_log_le_self _ hn.ne'

theorem hi (n : ℕ) : n < 16 ^ (height n + 1) :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 16) n

theorem at_height {n h : ℕ} (ha : 16^h ≤ n) (hb : n < 16^(h+1)) :
    height n = h := Nat.log_eq_of_pow_le_of_lt_pow ha hb

theorem height_pow (h : ℕ) : height (16^h) = h := Nat.log_pow (by decide) h

theorem height_lower {n h : ℕ} (ha : 16^h ≤ n) : h ≤ height n :=
  Nat.le_log_of_pow_le (by decide) ha

theorem height_bound {n h : ℕ} (hu : n ≤ 16^h) : height n ≤ h :=
  (height_mono hu).trans_eq (height_pow h)

theorem height_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    height a + height b ≤ height (a*b) ∧ height (a*b) ≤ height a + height b + 1 := by
  constructor
  · apply height_lower
    rw [pow_add]
    exact Nat.mul_le_mul (lo ha) (lo hb)
  · refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos ha hb).ne' ?_)
    rw [show (height a + height b + 1).succ = (height a+1)+(height b+1) by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hi a) (hi b)

def band (h : ℕ) := (Ico (16^h) (16^(h+1))).filter Nat.Prime

theorem mem_band {p h : ℕ} : p ∈ band h ↔ p.Prime ∧ height p = h := by
  rw [band,mem_filter,mem_Ico]
  constructor
  · exact fun e => ⟨e.2,at_height e.1.1 e.1.2⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨⟨lo hp.pos,hi p⟩,hp⟩

theorem band_bounds {p h : ℕ} (hp : p ∈ band h) :
    16^h ≤ p ∧ p < 16^(h+1) :=
  mem_Ico.mp (mem_filter.mp hp).1

/-- An explicit upper bound from Chebyshev's theta inequality. -/
theorem large_prime_count {s : Finset ℕ} {X h : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ 16^h ≤ p ∧ p ≤ X) :
    s.card * h ≤ X := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have htheta := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)
  have hsum : ∑ p ∈ s, Real.log (p:ℝ) ≤ Real.log 4 * X := by
    refine le_trans ?_ htheta
    rw [Chebyshev.theta,Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp',_,hu⟩ := hs p hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,hu⟩,hp'⟩
    · intro p hp _
      apply Real.log_nonneg
      exact_mod_cast (mem_filter.mp hp).2.one_le
  have hle : ∑ _p ∈ s, (h:ℝ) * Real.log 4 ≤ ∑ p ∈ s, Real.log (p:ℝ) := by
    refine sum_le_sum fun p hp => ?_
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 4 ≤ 16) h).trans (hs p hp).2.1
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hle
  rw [mul_comm (Real.log 4)] at hsum
  have hu := le_of_mul_le_mul_right (hle.trans hsum) h4
  exact_mod_cast hu

theorem band_count (h : ℕ) : (band h).card * h ≤ 16^(h+1) :=
  large_prime_count fun _ hp =>
    ⟨(mem_band.mp hp).1,(band_bounds hp).1,(band_bounds hp).2.le⟩

theorem band_reciprocal {h : ℕ} (hh : 0 < h) :
    ∑ p ∈ band h, 1/(p:ℝ) ≤ 16 / (h:ℝ) := by
  calc
    _ ≤ ∑ _p ∈ band h, 1 / (16:ℝ)^h := by
      refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (band_bounds hp).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hle : ((band h).card:ℝ) * h ≤ 16^(h+1) := by exact_mod_cast band_count h
      rw [pow_succ'] at hle
      field_simp
      linarith

end PrimitiveGrowth.Blocks

end
