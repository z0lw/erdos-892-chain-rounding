module

public import Erdos892.FlowMix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When a single divergent series obstructs all finite plans
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

/-- One constant for all prefix lengths, with possibly different plans. -/
def Valid (X : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ l, Realizes X w l t

/-- Summability with respect to one sequence of vertex masses. -/
def Converges (X : ℕ → ℕ) (w H : ℕ → ℝ) : Prop :=
  Summable (fun i => w i * low H (X i))

/-- This condition is pointwise in the flow. There is no uniform bound in the definition. -/
def EveryFlow (X : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ e, Law 1 e → Converges X w (income 1 e)

variable {X : ℕ → ℕ} {w H J : ℕ → ℝ} {k R t : ℝ} {e : EdgeMass}

theorem converges_iff (hw : ∀ i, 0 ≤ w i) (hh : ∀ n, 0 ≤ H n) :
    Converges X w H ↔ ∃ C : ℝ, 0 < C ∧ ∀ l, score X w H l ≤ C := by
  let f := fun i => w i * low H (X i)
  have hp : ∀ i, 0 ≤ f i := fun i => mul_nonneg (hw _) (low_nonneg hh _)
  constructor
  · intro h
    change Summable f at h
    refine ⟨(∑' i, f i) + 1,add_pos_of_nonneg_of_pos (tsum_nonneg hp) one_pos,fun l => ?_⟩
    exact (h.sum_le_tsum (range (l+1)) (fun i _ => hp i)).trans (le_add_of_nonneg_right zero_le_one)
  · rintro ⟨C,hc,h⟩
    refine summable_of_sum_range_le (c := C) hp (fun n => ?_)
    cases n with
    | zero => simpa using hc.le
    | succ n => exact h n

theorem Converges.dom (hj : Converges X w J) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i)
    (hh : ∀ n, 0 ≤ H n) (hk : 0 < k) (h : ∀ n, 0 < n → k * H n ≤ J n) :
    Converges X w H := by
  change Summable (fun i => w i * low J (X i)) at hj
  refine (hj.mul_left k⁻¹).of_nonneg_of_le
    (fun i => mul_nonneg (hw _) (low_nonneg hh _)) (fun i => ?_)
  rw [le_inv_mul_iff₀ hk,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (low_dom hk.le h (hp _)) (hw i)

/-- Countable mixtures turn pointwise finiteness into uniform boundedness. -/
theorem EveryFlow.uniform (h : EveryFlow X w) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    ∃ C : ℝ, 0 < C ∧ ∀ e, Law 1 e → ∀ l, score X w (income 1 e) l ≤ C := by
  by_contra! hu
  have big (j : ℕ) : ∃ e, Law 1 e ∧ ∃ l,
      ((j:ℝ)+1) / weight j < score X w (income 1 e) l :=
    hu _ (div_pos (by positivity) (weight_pos j))
  choose F hf l hl using big
  have hm := fun i => (weight_pos i).le
  have hb := blend_law hm weight_sum hf
  obtain ⟨C,_,hc⟩ := (converges_iff hw hb.nonneg).mp (h _ hb)
  obtain ⟨j,hj⟩ := exists_nat_gt C
  have hd := score_dom hp hw (hm j)
    (fun n _ => blend_dominates hm weight_sum hf j n) (l j)
  have he := (div_lt_iff₀' (weight_pos j)).mp (hl j)
  linarith [hd.trans (hc (l j))]

theorem Law.zero_score (h : Law 0 e) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (l : ℕ) :
    score X w (income 0 e) l ≤ 0 := by
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) ?_
  exact (low_le _ (hp i) le_rfl).trans (h.le_root (hp i))

theorem uniform_all {C : ℝ} (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ e, Law 1 e → ∀ l, score X w (income 1 e) l ≤ C)
    (h : Law R e) (l : ℕ) : score X w (income R e) l ≤ C * R := by
  rcases eq_or_lt_of_le h.root with he|he
  · subst R
    rw [mul_zero]
    exact h.zero_score hp hw l
  obtain ⟨hs,hc⟩ := h.normalize he
  exact (inv_mul_le_iff₀' he).mp
    ((score_dom hp hw (inv_nonneg.mpr he.le) (fun n _ => (hc n).le) l).trans (hu _ hs l))

/-- The weighted convergence criterion for arbitrary nonnegative increments. -/
theorem series_iff (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    Valid X w ↔ EveryFlow X w := by
  constructor
  · rintro ⟨t,ht,h⟩ e he
    refine (converges_iff hw he.nonneg).mpr ⟨1/t,by positivity,fun l => ?_⟩
    exact (le_div_iff₀' ht).mpr ((finite_iff hm hp hw ht.le).mp (h l) _ _ he)
  · intro h
    obtain ⟨C,hc,hu⟩ := h.uniform hp hw
    refine ⟨C⁻¹,by positivity,fun l => (finite_iff hm hp hw (by positivity)).mpr ?_⟩
    exact fun R e he => (inv_mul_le_iff₀ hc).mpr (uniform_all hp hw hu he l)

end PrimitiveGrowth.Flow

end
