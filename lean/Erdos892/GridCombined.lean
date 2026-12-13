module

public import Erdos892.SeriesSolution
public import Erdos892.Statements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three answers, with integer tables and summability in the classifications
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

open Flow

/-- The two series tests are independent of the prior gcd argument.
The middle part is the attributed result of Phal and Gemini. -/
theorem erdos_892_series :
    (∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) →
      (HasMajorant b ↔ ∀ g : Table, Grid g → Summable (fun i => low (visit g) (b i)))) ∧
    (∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) →
      (∀ i j k, ¬ b i ∣ b j → ¬ b j ∣ b i → Nat.gcd (b i) (b j) ≠ b k) →
      ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ (∀ i, 1 < a i) ∧ ∀ i, a i ≤ 16384 * b i) ∧
    (∀ n : ℕ → ℕ, StrictMono n →
      (DenseAt (dyadic n) ↔ (∀ i, 0 < n i) ∧
        ∀ g : Table, Grid g → Summable (fun i => (dyadic n i:ℝ) * low (visit g) (dyadic n i)))) :=
  ⟨fun b hb hp => growth_grid b hb.monotone hp,gcd_case,density_all⟩

end PrimitiveGrowth

end
