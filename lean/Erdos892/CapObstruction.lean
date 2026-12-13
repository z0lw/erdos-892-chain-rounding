module

public import Erdos892.BandInputs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples from common cheap cutoffs
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

variable {M : ℕ → ℕ} {B : EdgeMass → Prop}

theorem no_growth (hm : ∀ j, 2 ≤ M j) : ¬ HasMajorant (numbers M) := by
  intro h
  obtain ⟨t,ht,f,z,hf,hF⟩ := (GrowthLP.unbounded_criterion _ (numbers_pos hm)).mp h
  obtain ⟨R,_,hr⟩ := Windows.thin (t/2) (by positivity)
  have hp : 0 < 2*M R := by have := hm R; omega
  obtain ⟨x,hx,hl⟩ := hr f z hf _ hp
  obtain ⟨i,hi,hw⟩ := rank_interior M R hx
  have hq := hF i
  rw [hi] at hq
  have hw' : (x:ℝ) ≤ 2 * (i:ℝ) := by exact_mod_cast hw
  linarith [mul_le_mul_of_nonneg_left hw' ht.le]

theorem no_peaks (hm : ∀ j, 2 ≤ M j) : ¬ DenseAt (dyadic (exponents M)) := by
  rintro ⟨A,ha,c,hc,hA⟩
  obtain ⟨R,_,hr⟩ := Windows.primitive_thin (c/2) (by positivity)
  have hp : 0 < 2*M R := by have := hm R; omega
  obtain ⟨x,hx,hl⟩ := hr A ha _ hp
  obtain ⟨i,hi,hw⟩ := power_interior M R hm hx
  have hq := (hA i).trans_le (Nat.cast_le.mpr (card_le_card (trunc_mono A hi)))
  have hw' : (x:ℝ) ≤ 2 * (dyadic (exponents M) i:ℝ) := by exact_mod_cast hw
  linarith [mul_le_mul_of_nonneg_left hw' hc.le]

/-- One input of each type fools the entire family, including its walks with
a missing prime at the root. The input depends on the family, never on a walk. -/
theorem Cheap.counterexamples (hf : Cheap B) :
    (∃ b : ℕ → ℕ, StrictMono b ∧ (∀ i, 0 < b i) ∧ ¬ HasMajorant b ∧
      ∀ P, Kernel P → B P → Summable (fun i => low (hits P) (b i))) ∧
    (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧ ¬ DenseAt (dyadic n) ∧
      ∀ P, Kernel P → B P → Summable (fun i => (dyadic n i:ℝ)*low (hits P) (dyadic n i))) := by
  obtain ⟨M,hm,hg⟩ := hf.bands
  refine ⟨⟨numbers M,numbers_strict hm,numbers_pos hm,no_growth hm,fun P hp hb => ?_⟩,
    exponents M,exponents_strict hm,exponents_pos hm,no_peaks hm,
    hg _ _ (dyadic_samples (exponents_strict hm)) (dyadic_mem hm)⟩
  simpa only [Converges,one_mul] using hg _ _ (numbers_samples hm) (numbers_mem hm) P hp hb

/-- With no slack in the first row even a restriction on that row alone fails. -/
theorem root_counterexamples {D : ℕ → ℕ} (hf : ¬ Fits D) :
    (∃ b : ℕ → ℕ, StrictMono b ∧ (∀ i, 0 < b i) ∧ ¬ HasMajorant b ∧
      ∀ P, Kernel P → RootFloor D P → Summable (fun i => low (hits P) (b i))) ∧
    (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧ ¬ DenseAt (dyadic n) ∧
      ∀ P, Kernel P → RootFloor D P →
        Summable (fun i => (dyadic n i:ℝ)*low (hits P) (dyadic n i))) :=
  (root_cheap hf).counterexamples

end PrimitiveGrowth.Flow.Caps

end
