module

public import Erdos892.Growth
public import Erdos892.Density
public import Erdos892.PhalGemini

/-!
# Three questions in Erdős problem 892

The two numbers are defined solely in terms of the input in Numbers.lean.
The greatest-common-divisor result in the middle is prior work by Phal and
Gemini. Only that implication is imported as an existing solution.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

/-- The general domination question with a strict integer constant. -/
theorem general (b : ℕ → ℕ) (hp : ∀ i, 0 < b i) :
    HasPrimitiveBelow b ↔ Uniform (growthNumber b) :=
  (strict_iff hp).trans (growth_numbers_iff hp)

/-- Phal and Gemini's theorem, with their convention on a nontrivial gcd.
This is a wrapper around the attributed proof, not a new gcd result. -/
theorem gcd_case (b : ℕ → ℕ) (hb : StrictMono b) (hp : ∀ i, 0 < b i)
    (hg : ∀ i j k, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b k) :
    ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ (∀ i, 1 < a i) ∧ ∀ i, a i ≤ 16384 * b i := by
  obtain ⟨a, hm, ha, hd, hu⟩ := Erdos892.erdos_892_part2_uniform b hb hp hg
  exact ⟨a, ⟨hm, fun i => (ha i).trans' Nat.zero_lt_one, hd⟩, ha, hu⟩

/-- The same gcd hypothesis with pairwise distinct indices. -/
theorem gcd_distinct (b : ℕ → ℕ) (hb : StrictMono b) (hp : ∀ i, 0 < b i)
    (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (b i) (b j) ≠ b k) :
    ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ (∀ i, 1 < a i) ∧ ∀ i, a i ≤ 16384 * b i :=
  Erdos892.erdos_892_part2_quasi_primitive b hb hp hg

/-- The dyadic question, using the inclusive right endpoint. -/
theorem peaks (n : ℕ → ℕ) (hn : StrictMono n) :
    DenseAt (dyadic n) ↔ Uniform (peakNumber (dyadic n)) :=
  density_numbers_iff (dyadic_mono hn.monotone) (dyadic_pos n)

/-- An explicit conjunction of the three statements. The counting set
is truncated to 1 ≤ a ≤ 2^(n i). Sequence indices start at zero. -/
theorem erdos_892 :
    (∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) →
      ((∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
        (∀ i j, i ≠ j → ¬a i ∣ a j) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ i, (a i : ℝ) ≤ C * b i) ↔
        ∃ c : ℝ, 0 < c ∧ ∀ l, c ≤ growthNumber b l)) ∧
    (∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) →
      (∀ i j k, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b k) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
        (∀ i j, i ≠ j → ¬a i ∣ a j) ∧ ∀ i, a i ≤ 16384 * b i) ∧
    (∀ n : ℕ → ℕ, StrictMono n →
      ((∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ (∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ i, c * ((2 ^ n i : ℕ) : ℝ) <
          ((trunc A (2 ^ n i)).card : ℝ)) ↔
        ∃ c : ℝ, 0 < c ∧ ∀ l, c ≤ peakNumber (fun i => 2 ^ n i) l)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b _ hp
    simpa only [HasMajorant, IsPrimitiveSeq, Uniform, and_assoc] using growth_numbers_iff hp
  · intro b hb hp hg
    obtain ⟨a, ⟨hm, ha, hd⟩, _, hu⟩ := gcd_case b hb hp hg
    exact ⟨a, hm, ha, hd, hu⟩
  · intro n hn
    simpa only [DenseAt, Primitive, Uniform, dyadic, and_assoc] using! peaks n hn

/-- The open right endpoint is also classified. The quota still uses 2^n.
In particular, this makes no assumption that an initial cutoff of 1
or smaller can be ignored. -/
theorem strict_peaks (n : ℕ → ℕ) (hn : StrictMono n) :
    (∃ A : Set ℕ, Primitive A ∧ ∃ c : ℝ, 0 < c ∧ ∀ i,
      c * ((dyadic n i : ℕ) : ℝ) < ((trunc A (dyadic n i - 1)).card : ℝ)) ↔
    ∃ t : ℝ, 0 < t ∧ Test (fun i => dyadic n i - 1) (fun i => t * dyadic n i) := by
  constructor
  · rintro ⟨A, hA, c, hc, h⟩
    exact ⟨c, hc, meets_test ⟨A, hA, fun i => (h i).le⟩⟩
  · rintro ⟨t, ht, h⟩
    have hm : Monotone (fun i => dyadic n i - 1) :=
      fun _ _ hle => Nat.sub_le_sub_right (dyadic_mono hn.monotone hle) _
    obtain ⟨A, hA, hx⟩ := test_meets hm h
    refine ⟨A, hA, t / 2, half_pos ht, fun i => ?_⟩
    have hp : (0 : ℝ) < dyadic n i := by exact_mod_cast dyadic_pos n i
    exact (mul_lt_mul_of_pos_right (half_lt_self ht) hp).trans_le (hx i)

end PrimitiveGrowth

end
