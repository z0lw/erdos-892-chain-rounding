module

public import Erdos892.CapObstruction
public import Erdos892.CapComparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp denominator threshold for both series criteria
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

/-- Does the restricted convergence test characterize all strictly increasing inputs? -/
def GrowthTest (B : EdgeMass → Prop) : Prop :=
  ∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) →
    (HasMajorant b ↔ ∀ P, Kernel P → B P → Summable (fun i => low (hits P) (b i)))

def DensityTest (B : EdgeMass → Prop) : Prop :=
  ∀ n : ℕ → ℕ, StrictMono n → (∀ i, 0 < n i) →
    (DenseAt (dyadic n) ↔ ∀ P, Kernel P → B P →
      Summable (fun i => (dyadic n i:ℝ) * low (hits P) (dyadic n i)))

variable {D : ℕ → ℕ} {B : EdgeMass → Prop} {X : ℕ → ℕ} {w : ℕ → ℝ}

/-- The sufficient condition also works for arbitrary nonnegative increments.
Monotonicity of cutoffs is unnecessary for this comparison of series. -/
theorem coded_iff {W : ℕ → ℕ} (h : Schedule D) (hW : Schedule W)
    (hf : Budget D W) (z : Table)
    (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    EveryFlow X w ↔ EveryWalk X w (Coded D W z) := by
  refine ⟨fun he => he.walks _,fun he => ?_⟩
  obtain ⟨c,hc,hq⟩ := coded_dominate h hW hf
  apply EveryFullGrid.flows _ hp hw
  intro g hg
  have ht := hg.kernel
  obtain ⟨Q,hQ,hE,hD⟩ := hq _ ht z
  rw [show visit g = hits (transition g) from (funext hg.grid.hits).symm]
  exact (he Q hQ hE).dom hp hw ht.hits_nonneg hc hD

theorem capped_iff (h : Schedule D) (hf : Fits D) (hb : ∀ P, Kernel P → Exact D P → B P)
    (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    EveryFlow X w ↔ EveryWalk X w B :=
  ⟨fun he => he.walks B, fun he =>
    (coded_iff h unit_schedule (unit_budget.mpr hf) (fun _ _ => 0) hp hw).mpr
      fun P hP hE => he P hP (hb _ hP hE.exact)⟩

theorem growth (h : Schedule D) (hf : Fits D) (hb : ∀ P, Kernel P → Exact D P → B P)
    (b : ℕ → ℕ) (hm : Monotone b) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ ∀ P, Kernel P → B P → Summable (fun i => low (hits P) (b i)) := by
  simpa only [EveryWalk,Converges,one_mul] using
    (growth_flows hm hp).trans (capped_iff h hf hb hp (fun _ => zero_le_one))

theorem density (h : Schedule D) (hf : Fits D) (hb : ∀ P, Kernel P → Exact D P → B P) :
    DensityTest B :=
  fun n hn hp => (density_flows n hn hp).trans
    (capped_iff h hf hb (dyadic_pos n) (fun _ => Nat.cast_nonneg _))

theorem quotas (h : Schedule D) (hf : Fits D) (hb : ∀ P, Kernel P → Exact D P → B P)
    (hm : Monotone X) (hp : ∀ i, 2 ≤ X i) (hw : ∀ i, 0 ≤ w i) :
    (∃ c : ℝ, 0 < c ∧ Meets X (fun i => c * quota w i)) ↔ EveryWalk X w B :=
  (quota_flows hm hp hw).trans (capped_iff h hf hb (fun i => lt_of_lt_of_le
    (by decide : 0 < 2) (hp i)) hw)

/-- Sufficiency needs only the smallest class. For necessity it suffices that
the first row respect the floor or omit the prime, with no conditions on later rows. -/
theorem threshold (h : Schedule D) (inc : ∀ P, Kernel P → Exact D P → B P)
    (cap : ∀ P, Kernel P → B P → RootFloor D P) :
    (GrowthTest B ↔ Fits D) ∧ (DensityTest B ↔ Fits D) := by
  refine ⟨⟨?_,fun hf b hb hp => growth h hf inc b hb.monotone hp⟩,
    ⟨?_,fun hf => density h hf inc⟩⟩
  · intro ht
    by_contra hn
    obtain ⟨b,hs,hp,hb,hw⟩ := (root_counterexamples hn).1
    exact hb ((ht b hs hp).mpr fun P hP hB => hw P hP (cap P hP hB))
  · intro ht
    by_contra hn
    obtain ⟨n,hs,hp,hn',hw⟩ := (root_counterexamples hn).2
    exact hn' ((ht n hs hp).mpr fun P hP hB => hw P hP (cap P hP hB))

theorem exact_iff (h : Schedule D) :
    (GrowthTest (Exact D) ↔ Fits D) ∧ (DensityTest (Exact D) ↔ Fits D) :=
  threshold h (fun _ _ he => he) (fun _ _ he => (he.allowed h).floor)

theorem allowed_iff (h : Schedule D) :
    (GrowthTest (Allowed D) ↔ Fits D) ∧ (DensityTest (Allowed D) ↔ Fits D) :=
  threshold h (fun _ _ he => he.allowed h) (fun _ _ he => he.floor)

theorem root_iff (h : Schedule D) :
    (GrowthTest (RootFloor D) ↔ Fits D) ∧ (DensityTest (RootFloor D) ↔ Fits D) :=
  threshold h (fun _ _ he => (he.allowed h).floor) (fun _ _ he => he)

/-- Exactly when can the residue of the positive numerator be specified
independently on every prime step? Even the all-zero specification forces the
strict budget. Each half of the theorem is a separate equivalence. -/
theorem residue_threshold {W : ℕ → ℕ} (h : Schedule D) (hw : Schedule W) :
    ((∀ z : Table, GrowthTest (Coded D W z)) ↔ Budget D W) ∧
    ((∀ z : Table, DensityTest (Coded D W z)) ↔ Budget D W) := by
  constructor
  · constructor
    · intro ht
      by_contra hn
      obtain ⟨b,hs,hp,hb,hu⟩ := ((minimum_cheap hn).counterexamples).1
      exact hb ((ht (fun _ _ => 0) b hs hp).mpr
        fun P hP hB => hu P hP (zero_minimum hB))
    · intro hf z b hb hp
      simpa only [EveryWalk,Converges,one_mul] using
        (growth_flows hb.monotone hp).trans (coded_iff h hw hf z hp (fun _ => zero_le_one))
  · constructor
    · intro ht
      by_contra hn
      obtain ⟨n,hs,hp,hn',hu⟩ := ((minimum_cheap hn).counterexamples).2
      exact hn' ((ht (fun _ _ => 0) n hs hp).mpr
        fun P hP hB => hu P hP (zero_minimum hB))
    · exact fun hf z n hn hp =>
        (density_flows n hn hp).trans (coded_iff h hw hf z (dyadic_pos n)
          (fun _ => Nat.cast_nonneg _))

end PrimitiveGrowth.Flow.Caps

end
