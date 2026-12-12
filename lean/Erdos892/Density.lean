module

public import Erdos892.Numbers

/-!
# A numerical test for positive density at prescribed cutoffs

Only positivity and monotonicity of the cutoffs are used. The result
applies to arbitrary integer cutoffs and includes all powers of two.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

theorem peak_uniform {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 0 < X i)
    (h : DenseAt X) : Uniform (peakNumber X) := by
  obtain ⟨A, hA, c, hc, ha⟩ := h
  let t := min (c / 4) 1
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  refine ⟨t, ht, fun l => le_level ht (min_le_right _ _) ?_⟩
  obtain ⟨v, hv, hr⟩ := row_of_primitive hA (hp l)
  refine ⟨v, hv, fun i hi => ?_⟩
  have hx : (0 : ℝ) < X i := by exact_mod_cast hp i
  have hpos : (0 : ℝ) < (trunc A (X i)).card := (mul_pos hc hx).trans (ha i)
  have hnat : 0 < (trunc A (X i)).card := by exact_mod_cast hpos
  calc
    t * X i ≤ c / 4 * X i := mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le
    _ ≤ ((trunc A (X i)).card : ℝ) / 4 := by linarith [ha i]
    _ ≤ _ := hr _ (hm hi) hnat

theorem density_of_often {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 0 < X i)
    (h : Often (peakNumber X)) : DenseAt X := by
  obtain ⟨c, hc, hl⟩ := h
  apply (density_iff hm hp).2
  refine ⟨c / 2, half_pos hc, ?_⟩
  apply meets_test
  apply compact
  intro k
  obtain ⟨l, hkl, hcl⟩ := hl k
  obtain ⟨t, ht, _, v, hv, hvq⟩ := trial_of_level (R := PeakTrial X l) hc hcl
  obtain ⟨A, hA, _, hr⟩ := round_finite (interior_box (hp l) hv)
  refine ⟨A, hA, fun i hi => ?_⟩
  exact (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (X i))).trans
    ((hvq i (hi.trans hkl)).trans (hr _ (hm (hi.trans hkl))))

theorem density_numbers_iff {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 0 < X i) :
    DenseAt X ↔ Uniform (peakNumber X) :=
  ⟨peak_uniform hm hp, fun h => density_of_often hm hp h.often⟩

theorem density_often_iff {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 0 < X i) :
    DenseAt X ↔ Often (peakNumber X) :=
  ⟨fun h => (peak_uniform hm hp h).often, density_of_often hm hp⟩

end PrimitiveGrowth

end
