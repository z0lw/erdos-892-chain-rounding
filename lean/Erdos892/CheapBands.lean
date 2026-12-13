module

public import Erdos892.RootRigidity
public import Erdos892.SeriesSolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long intervals invisible to a whole class of convergence tests
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

def span (j : ℕ) : ℕ := 4*(j+1)

theorem span_pos (j : ℕ) : 0 < span j := by unfold span; omega

def Band (M : ℕ → ℕ) (x : ℕ) : Prop := ∃ j, M j ≤ x ∧ x ≤ span j * M j

/-- A finite bound on total increment through the last deadline. -/
structure Samples (X : ℕ → ℕ) (w : ℕ → ℝ) : Prop where
  strict : StrictMono X
  nonneg : ∀ i, 0 ≤ w i
  size : ∀ i, ∑ j ∈ range (i+1), w j ≤ 2 * (X i:ℝ)

variable {X M : ℕ → ℕ} {w : ℕ → ℝ} {P : EdgeMass} {B : EdgeMass → Prop}

theorem Samples.bound (h : Samples X w) (s : Finset ℕ) (Y : ℕ)
    (hy : ∀ i ∈ s, X i ≤ Y) : ∑ i ∈ s, w i ≤ 2 * (Y:ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  calc
    _ ≤ ∑ j ∈ range (s.max' hs + 1), w j := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => h.nonneg _)
      exact mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))
    _ ≤ _ := (h.size _).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hy _ (s.max'_mem hs))) (by norm_num))

theorem Samples.missing (h : Samples X w) (hp : Kernel P) (hn : ¬ Starts P) :
    Converges X w (hits P) := by
  unfold Starts at hn
  push Not at hn
  obtain ⟨p,hpr,hz⟩ := hn
  refine summable_of_ne_finset_zero (s := range p) (fun i hi => ?_)
  have hu : p ≤ X i := (Nat.le_of_not_lt (fun hh => hi (mem_range.mpr hh))).trans
    (h.strict.id_le i)
  have hl : low (hits P) (X i) = 0 := by
    refine le_antisymm ((low_le _ hpr.pos hu).trans_eq ?_) (low_nonneg hp.hits_nonneg _)
    rw [prime_visit P hpr,hz]
  rw [hl,mul_zero]

theorem group_bound (h : Samples X w) (hp : Kernel P) (s : Finset ℕ) (j : ℕ)
    (ha : 2 ≤ M j) (hs : ∀ i ∈ s, M j ≤ X i ∧ X i ≤ span j * M j)
    (hc : (M j:ℝ) * hits P (M j) ≤ (1/2:ℝ)^j / (2*span j)) :
    ∑ i ∈ s, w i * low (hits P) (X i) ≤ (1/2:ℝ)^j := by
  calc
    _ ≤ ∑ i ∈ s, w i * hits P (M j) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (low_le _ (by omega) (hs i hi).1) (h.nonneg i)
    _ = (∑ i ∈ s, w i) * hits P (M j) := (sum_mul _ _ _).symm
    _ ≤ 2 * (↑(span j * M j):ℝ) * hits P (M j) :=
      mul_le_mul_of_nonneg_right (h.bound s _ (fun i hi => (hs _ hi).2)) (hp.hits_nonneg _)
    _ ≤ _ := by
      have := span_pos j
      rw [le_div_iff₀ (by positivity)] at hc
      rw [Nat.cast_mul]
      linarith

theorem bands_converge (h : Samples X w) (hp : Kernel P) (hm : ∀ j, 2 ≤ M j)
    (hx : ∀ i, Band M (X i))
    (hc : ∀ j, (M j:ℝ) * hits P (M j) ≤ (1/2:ℝ)^j / (2*span j)) :
    Converges X w (hits P) := by
  unfold Band at hx
  choose r hr using hx
  have hg := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  refine summable_of_sum_le (c := ∑' j : ℕ, (1/2:ℝ)^j)
    (fun i => mul_nonneg (h.nonneg _) (low_nonneg hp.hits_nonneg _)) (fun s => ?_)
  have ht : ∀ i ∈ s, r i ∈ s.image r := fun i hi => mem_image_of_mem r hi
  rw [← sum_fiberwise_of_maps_to ht]
  refine le_trans ?_ (hg.sum_le_tsum (s.image r) (fun j _ => by positivity))
  refine sum_le_sum fun j _ => group_bound h hp _ j (hm j) ?_ (hc j)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact hr i

theorem Cheap.bands (hc : Cheap B) :
    ∃ M, (∀ j, 2 ≤ M j) ∧
      ∀ X w, Samples X w → (∀ i, Band M (X i)) →
        ∀ P, Kernel P → B P → Converges X w (hits P) := by
  have aux (j : ℕ) := hc ((1/2:ℝ)^j / (2*span j)) (by have := span_pos j; positivity)
  choose M hm h using aux
  refine ⟨M,hm,fun X w hs hx P hp hb => ?_⟩
  by_cases hh : Starts P
  · exact bands_converge hs hp hm hx (fun j => h j P hp hb hh)
  · exact hs.missing hp hh

end PrimitiveGrowth.Flow.Caps

end
