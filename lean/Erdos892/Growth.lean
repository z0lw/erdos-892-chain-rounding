module

public import Erdos892.Comparison

/-!
# The classification from finite numbers

The bounds from the finite comparison are independent of the length l.
A uniform lower bound gives a **single** dilation and a **single** set,
even when the bound is known only on an unbounded subsequence.
-/

@[expose] public section

namespace PrimitiveGrowth

theorem reaches_of_majorant {b : ℕ → ℕ} (hg : HasMajorant b) :
    ∃ D : ℕ, 0 < D ∧ ∀ l, Reaches b l D := by
  obtain ⟨a, ha, D, hd, hab⟩ := growth_iff_nat.mp hg
  exact ⟨D, hd, fun _ => ⟨hd, Set.range a, primitive_range ha,
    fun i _ => trunc_range_lower ha (hab i)⟩⟩

theorem majorant_of_reaches {b : ℕ → ℕ} {D : ℕ} (hD : 0 < D)
    (h : ∀ l, Reaches b l D) : HasMajorant b := by
  have hmeet : Meets (fun i => D * b i) (fun i => (i : ℝ) + 1) := by
    apply compact
    intro l
    obtain ⟨_, A, hA, ha⟩ := h l
    refine ⟨A, hA, fun i hi => ?_⟩
    exact_mod_cast ha i hi
  obtain ⟨B, hB, hb⟩ := hmeet
  have hnat (i : ℕ) : i + 1 ≤ (trunc B (D * b i)).card := by
    have hi : (i : ℝ) + 1 ≤ ((trunc B (D * b i)).card : ℝ) := hb i
    exact_mod_cast hi
  obtain ⟨a, ha, hu⟩ := sequence_of_lower hB hnat
  exact growth_iff_nat.mpr ⟨a, ha, D, hD, hu⟩

theorem growth_uniform {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) (hg : HasMajorant b) :
    Uniform (growthNumber b) := by
  obtain ⟨D, hd, h⟩ := reaches_of_majorant hg
  exact ⟨1 / ((2 : ℝ) ^ 9 * D), by positivity, fun l => trial_of_reaches hp (h l)⟩

theorem growth_of_often {b : ℕ → ℕ} (hp : ∀ i, 0 < b i)
    (h : Often (growthNumber b)) : HasMajorant b := by
  obtain ⟨c, hc, h⟩ := h
  let D := ⌈(2 : ℝ) ^ 18 / c⌉₊
  have hD : 0 < D := Nat.ceil_pos.mpr (by positivity)
  refine majorant_of_reaches hD (fun k => ?_)
  obtain ⟨l, hkl, hl⟩ := h k
  have hbest : (best b l : ℝ) ≤ (2 : ℝ) ^ 18 / c :=
    (le_div_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
      (finite_comparison hp l).2)
  have hbD : best b l ≤ D := Nat.cast_le.mp (hbest.trans (Nat.le_ceil _))
  obtain ⟨_, A, hA, ha⟩ := reaches_mono (best_reaches hp l) hbD
  exact ⟨hD, A, hA, fun i hi => ha i (hi.trans hkl)⟩

/-- Test with no unspecified dilation in its input. This result even
holds for a nonmonotone sequence of positive deadlines. -/
theorem growth_numbers_iff {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ Uniform (growthNumber b) :=
  ⟨growth_uniform hp, fun h => growth_of_often hp h.often⟩

theorem growth_often_iff {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ Often (growthNumber b) :=
  ⟨fun h => (growth_uniform hp h).often, growth_of_often hp⟩

end PrimitiveGrowth

end
