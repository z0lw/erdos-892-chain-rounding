module

public import Erdos892.DualRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling and countable mixtures of prime-step flows
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

variable {a n N l : ℕ} {k R : ℝ} {e : EdgeMass} {H J w : ℕ → ℝ} {X : ℕ → ℕ}

theorem low_dom (hk : 0 ≤ k) (h : ∀ d, 0 < d → k * H d ≤ J d) (hn : 0 < n) :
    k * low H n ≤ low J n := by
  refine le_low hn (fun d hd => ?_)
  obtain ⟨ha,hu⟩ := mem_Icc.mp hd
  exact (mul_le_mul_of_nonneg_left (low_le H ha hu) hk).trans (h d ha)

theorem score_dom (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (hk : 0 ≤ k)
    (h : ∀ d, 0 < d → k * H d ≤ J d) (l : ℕ) :
    k * score X w H l ≤ score X w J l := by
  rw [score,score,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (low_dom hk h (hp _)) (hw i)

/-- Scaling is pointwise. No local finiteness of the set of children is needed. -/
noncomputable def scale (k : ℝ) (e : EdgeMass) : EdgeMass := fun a n => k * e a n

theorem scale_income (k R : ℝ) (e : EdgeMass) (n : ℕ) :
    income (k*R) (scale k e) n = k * income R e n := by
  simp only [income,scale,← mul_sum,mul_add]
  split <;> ring

theorem Law.scale (h : Law R e) (hk : 0 ≤ k) : Law (k*R) (Flow.scale k e) := by
  refine ⟨mul_nonneg hk h.root,fun a n ha => mul_nonneg hk (h.pos _ _ ha),fun a ha N => ?_⟩
  rw [scale_income,out]
  simp only [Flow.scale,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.spend _ ha _) hk

theorem Law.normalize (h : Law R e) (hr : 0 < R) :
    Law 1 (Flow.scale R⁻¹ e) ∧ ∀ n, R⁻¹ * income R e n = income 1 (Flow.scale R⁻¹ e) n := by
  have hc := h.scale (inv_nonneg.mpr hr.le)
  rw [inv_mul_cancel₀ hr.ne'] at hc
  refine ⟨hc,fun n => ?_⟩
  rw [← scale_income,inv_mul_cancel₀ hr.ne']

variable {m : ℕ → ℝ} {F : ℕ → EdgeMass}

noncomputable def blend (m : ℕ → ℝ) (F : ℕ → EdgeMass) : EdgeMass :=
  fun a n => ∑' j, m j * F j a n

theorem blend_edge (hm : ∀ j, 0 ≤ m j) (hs : HasSum m 1) (hf : ∀ j, Law 1 (F j))
    (ha : Arc a n) :
    HasSum (fun j => m j * F j a n) (blend m F a n) := by
  have h : Summable (fun j => m j * F j a n) := hs.summable.of_nonneg_of_le
    (fun j => mul_nonneg (hm j) ((hf j).pos _ _ ha))
    (fun j => mul_le_of_le_one_right (hm j) ((hf j).edge_le ha))
  exact h.hasSum

theorem blend_income (hm : ∀ j, 0 ≤ m j) (hs : HasSum m 1) (hf : ∀ j, Law 1 (F j))
    (n : ℕ) :
    HasSum (fun j => m j * income 1 (F j) n) (income 1 (blend m F) n) := by
  have h : HasSum (fun j => m j * (if n = 1 then 1 else 0)) (if n = 1 then 1 else 0) := by
    split
    · simpa using hs
    · simp
  simp only [income,mul_add,mul_sum]
  exact h.add (hasSum_sum (f := fun a j => m j * F j a n)
    (a := fun a => blend m F a n) fun a ha => blend_edge hm hs hf (mem_pred.mp ha))

theorem blend_law (hm : ∀ j, 0 ≤ m j) (hs : HasSum m 1) (hf : ∀ j, Law 1 (F j)) :
    Law 1 (blend m F) := by
  refine ⟨zero_le_one,fun a n ha => tsum_nonneg
    (fun j => mul_nonneg (hm j) ((hf j).pos _ _ ha)),fun a ha N => ?_⟩
  refine hasSum_le (fun j => mul_le_mul_of_nonneg_left ((hf j).spend a ha N) (hm j))
    ?_ (blend_income hm hs hf a)
  simp only [out,mul_sum]
  exact hasSum_sum (f := fun n j => m j * F j a n)
    (a := fun n => blend m F a n) fun n hn => blend_edge hm hs hf (mem_succ.mp hn).1

theorem blend_dominates (hm : ∀ j, 0 ≤ m j) (hs : HasSum m 1) (hf : ∀ j, Law 1 (F j))
    (j n : ℕ) : m j * income 1 (F j) n ≤ income 1 (blend m F) n := by
  have h := blend_income hm hs hf n
  exact (h.summable.le_tsum j (fun i _ => mul_nonneg (hm i) ((hf i).nonneg _))).trans_eq h.tsum_eq

noncomputable def weight (j : ℕ) : ℝ := (1/2 : ℝ) ^ (j+1)

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity

theorem weight_sum : HasSum weight 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (1/2 : ℝ)
  norm_num only [show ((1:ℝ)-1/2)⁻¹ * (1/2) = 1 by norm_num] at h
  unfold weight
  simp only [pow_succ]
  exact h

end PrimitiveGrowth.Flow

end
