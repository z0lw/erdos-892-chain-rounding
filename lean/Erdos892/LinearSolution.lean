module

public import Erdos892.ClipSharpness
public import Erdos892.Statements
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear solutions of the growth and density questions

The first characterization uses finite vectors and the original input.
The strict inequality version and the explicit three-part statement are
included to make the endpoint conventions visible.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

namespace GrowthLP

/-- Original deadlines, without clipping. -/
theorem general_criterion (b : ℕ → ℕ) (hb : StrictMono b) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ Uniform (raw b) :=
  raw_iff Blocks.round_all hb hp

/-- The same answer using just the first l+1 rows at zero-based index l. -/
theorem clipped_criterion (b : ℕ → ℕ) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ Uniform (score b) :=
  clipped_iff Blocks.round_all hp

theorem often_criterion (b : ℕ → ℕ) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ Often (score b) :=
  ⟨fun h => ((clipped_criterion b hp).mp h).often,sufficient Blocks.round_all hp⟩

theorem strict_criterion (b : ℕ → ℕ) (hp : ∀ i, 0 < b i) :
    HasPrimitiveBelow b ↔ Uniform (score b) :=
  (strict_iff hp).trans (clipped_criterion b hp)

theorem unbounded_criterion (b : ℕ → ℕ) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ ∃ t : ℝ, 0 < t ∧ ∃ f z : ℕ → ℝ, PeakLP.Plan f z ∧
      ∀ i : ℕ, t * ((i:ℝ)+1) ≤ ∑ u ∈ Icc 1 (b i), f u := by
  constructor
  · intro h
    obtain ⟨t,ht,_,hf⟩ := plan_of_majorant Blocks.round_all hp h
    exact ⟨t,ht,hf⟩
  · rintro ⟨t,ht,f,z,hf,hq⟩
    obtain ⟨D,hD,hr⟩ := round_expand (1/t) (by positivity)
    obtain ⟨A,ha,hA⟩ := hr f z hf
    refine majorant_of_reaches hD fun _ => ⟨hD,A,ha,fun i _ => ?_⟩
    have h : ((i:ℝ)+1) ≤ (trunc A (D*b i)).card := by
      refine le_trans ?_ (hA _ (hp i))
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ ht,mul_comm]
      exact hq i
    exact_mod_cast h

/-- Sharp comparison between the two numerical scores. -/
theorem comparison (b : ℕ → ℕ) (hb : StrictMono b) (hp : ∀ i, 0 < b i) (l : ℕ) :
    raw b l / 3 ≤ score b l ∧ score b l ≤ raw b l :=
  ⟨clip_third _ _ _,(clipped_comparison b hb hp l).2⟩

end GrowthLP

/-- A direct finite-row criterion without optimization notation. -/
theorem linear_rows (b : ℕ → ℕ) (hp : ∀ i, 0 < b i) :
    (∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      (∀ i j, i ≠ j → ¬ a i ∣ a j) ∧ ∃ C : ℝ, 0 < C ∧ ∀ i, (a i : ℝ) ≤ C * b i) ↔
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ l, ∃ f z : Row (l+1),
      ((∀ n ∈ Icc 1 (l+1), 0 ≤ entry f n ∧ entry f n ≤ entry z n ∧ entry z n ≤ 1) ∧
       (∀ a p : ℕ, 0 < a → p.Prime → a*p ≤ l+1 →
          entry z a + entry f (a*p) ≤ entry z (a*p))) ∧
      ∀ i ≤ l, t * ((i:ℝ)+1) ≤ ∑ n ∈ Icc 1 (min (b i) (l+1)), entry f n := by
  simpa only [HasMajorant,IsPrimitiveSeq,GrowthLP.Rows,GrowthLP.Edges,and_assoc]
    using GrowthLP.fixed_rows hp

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
