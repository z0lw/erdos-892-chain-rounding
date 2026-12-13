module

public import Erdos892.LinearSolution
public import Erdos892.Statements

/-!
# Combining the two linear classifications with the prior gcd theorem
-/

@[expose] public section

namespace PrimitiveGrowth

/-- An alternative to erdos_892, with linear scores in both classifications.
The middle part is precisely the attributed prior gcd theorem. -/
theorem erdos_892_linear :
    (∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) →
      (HasMajorant b ↔ Uniform (GrowthLP.score b))) ∧
    (∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) →
      (∀ i j k, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b k) →
      ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ (∀ i, 1 < a i) ∧ ∀ i, a i ≤ 16384 * b i) ∧
    (∀ n : ℕ → ℕ, StrictMono n →
      (DenseAt (dyadic n) ↔ (∀ i, 0 < n i) ∧ Uniform (PeakLP.score (dyadic n)))) :=
  ⟨fun b _ hp => GrowthLP.clipped_criterion b hp,gcd_case,PeakLP.dyadic_all⟩

end PrimitiveGrowth

end
