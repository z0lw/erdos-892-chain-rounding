module

public import Erdos892.ExactWalk
public import Erdos892.FiniteBlend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series formulations of the two classification questions
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

theorem density_all (n : ℕ → ℕ) (hn : StrictMono n) :
    DenseAt (dyadic n) ↔ (∀ i, 0 < n i) ∧
      ∀ g : Table, Grid g → Summable (fun i => (dyadic n i:ℝ) * low (visit g) (dyadic n i)) := by
  constructor
  · intro h
    have hp := ((PeakLP.dyadic_all n hn).mp h).1
    exact ⟨hp,(density_grid n hn hp).mp h⟩
  · rintro ⟨hp,h⟩
    exact (density_grid n hn hp).mpr h

/-- One choice of B handles unrestricted, rational, or small rational walks.
The growth statement allows repeated positive deadlines. -/
theorem walk_tests {B : EdgeMass → Prop} (hb : ∀ P, Kernel P → Small P → B P) :
    (∀ b : ℕ → ℕ, Monotone b → (∀ i, 0 < b i) →
      (HasMajorant b ↔ ∀ P, Kernel P → B P → Summable (fun i => low (hits P) (b i)))) ∧
    (∀ n : ℕ → ℕ, StrictMono n → (∀ i, 0 < n i) →
      (DenseAt (dyadic n) ↔ ∀ P, Kernel P → B P →
        Summable (fun i => (dyadic n i:ℝ) * low (hits P) (dyadic n i)))) :=
  ⟨fun b hm hp => growth_walks b hm hp hb,fun n hn hp => density_walks n hn hp hb⟩

/-- Both conclusions of Theorem 1.1 in the convergence paper with rational entries. -/
theorem rational_walks :
    (∀ b : ℕ → ℕ, Monotone b → (∀ i, 0 < b i) →
      (HasMajorant b ↔ ∀ P, Kernel P → Rational P → Summable (fun i => low (hits P) (b i)))) ∧
    (∀ n : ℕ → ℕ, StrictMono n → (∀ i, 0 < n i) →
      (DenseAt (dyadic n) ↔ ∀ P, Kernel P → Rational P →
        Summable (fun i => (dyadic n i:ℝ) * low (hits P) (dyadic n i)))) :=
  walk_tests (fun _ h hs => hs.rational h)

theorem small_walks :
    (∀ b : ℕ → ℕ, Monotone b → (∀ i, 0 < b i) →
      (HasMajorant b ↔ ∀ P, Kernel P → Small P → Summable (fun i => low (hits P) (b i)))) ∧
    (∀ n : ℕ → ℕ, StrictMono n → (∀ i, 0 < n i) →
      (DenseAt (dyadic n) ↔ ∀ P, Kernel P → Small P →
        Summable (fun i => (dyadic n i:ℝ) * low (hits P) (dyadic n i)))) :=
  walk_tests (fun _ _ hs => hs)

theorem real_walks :
    (∀ b : ℕ → ℕ, Monotone b → (∀ i, 0 < b i) →
      (HasMajorant b ↔ ∀ P, Kernel P → Summable (fun i => low (hits P) (b i)))) ∧
    (∀ n : ℕ → ℕ, StrictMono n → (∀ i, 0 < n i) →
      (DenseAt (dyadic n) ↔ ∀ P, Kernel P →
        Summable (fun i => (dyadic n i:ℝ) * low (hits P) (dyadic n i)))) := by
  simpa only [true_implies] using walk_tests (B := fun _ => True) (fun _ _ _ => trivial)

/-- Explicitly finite, bounded integer search at each prefix. -/
theorem growth_finite (b : ℕ → ℕ) (hm : Monotone b) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ ∃ C : ℝ, 0 < C ∧ ∀ l, ∀ c : Code (b l), Legal c →
      ∑ i ∈ range (l+1), low (visit (read c)) (b i) ≤ C := by
  simpa only [Bound,score,one_mul] using
    (growth_valid hm hp).trans (bound_iff hm hp (fun _ => zero_le_one))

theorem density_finite (n : ℕ → ℕ) (hn : StrictMono n) (hp : ∀ i, 0 < n i) :
    DenseAt (dyadic n) ↔ ∃ C : ℝ, 0 < C ∧ ∀ l, ∀ c : Code (dyadic n l), Legal c →
      ∑ i ∈ range (l+1), (dyadic n i : ℝ) * low (visit (read c)) (dyadic n i) ≤ C :=
  (PeakLP.dyadic_criterion n hn hp).trans ((density_valid (dyadic_double n hn)).trans
    (bound_iff (dyadic_mono hn.monotone) (dyadic_pos n) (fun _ => Nat.cast_nonneg _)))

end PrimitiveGrowth.Flow

end
