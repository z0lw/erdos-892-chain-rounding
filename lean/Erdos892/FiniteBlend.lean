module

public import Erdos892.FiniteGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite recipe for every entry of a divergent table
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

def depth (n : ℕ) : ℕ := Nat.log 2 (4*n^2) + 1

theorem depth_spec (n : ℕ) : (n:ℝ)^2 * (1/2:ℝ) ^ depth n ≤ 1/4 := by
  have hk : 4 * (n:ℝ)^2 ≤ (2:ℝ)^depth n := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*n^2)).le
  rw [one_div_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem weight_total (N : ℕ) : ∑ j ∈ range N, weight j = 1 - (1/2:ℝ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,weight,pow_succ]
    ring

noncomputable def approx (F : ℕ → EdgeMass) : EdgeMass :=
  fun a n => ∑ j ∈ range (depth n), weight j * F j a n

variable {F : ℕ → EdgeMass} {a n : ℕ} {X : ℕ → ℕ} {w : ℕ → ℝ}

theorem approx_close (hf : ∀ j, Law 1 (F j)) :
    Close (blend weight F) (approx F) := by
  have hm := fun j => (weight_pos j).le
  refine ⟨fun a n ha => sum_nonneg (fun j _ => mul_nonneg (hm _) ((hf j).pos _ _ ha)),
    fun a n ha => ?_,fun a n ha => ?_⟩
  · have h := blend_edge hm weight_sum hf ha
    exact (h.summable.sum_le_tsum _
      (fun j _ => mul_nonneg (hm _) ((hf j).pos _ _ ha))).trans_eq h.tsum_eq
  · have h := weight_sum.sub (blend_edge hm weight_sum hf ha)
    have hh := (h.summable.sum_le_tsum (range (depth n))
      (fun j _ => sub_nonneg.mpr (mul_le_of_le_one_right (hm _) ((hf j).edge_le ha)))).trans_eq
        h.tsum_eq
    rw [sum_sub_distrib,weight_total] at hh
    refine le_trans ?_ (depth_spec n)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold approx
    linarith

/-- The only conditional input to the finite recipe is a list of strict finite violations. -/
structure Witnesses (X : ℕ → ℕ) (w : ℕ → ℝ) where
  l : ℕ → ℕ
  c : ∀ j, Code (X (l j))
  valid : ∀ j, Legal (c j)
  high : ∀ j : ℕ, (32 * ((j:ℝ)+1)) / weight j < score X w (visit (read (c j))) (l j)

theorem witnesses (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i)
    (h : ¬Valid X w) : Nonempty (Witnesses X w) := by
  have h' := (certificates hm hp hw).mp h
  have hv := fun j : ℕ => h' _ (div_pos (by positivity : 0 < 32*((j:ℝ)+1)) (weight_pos j))
  choose l c hc hh using hv
  exact ⟨⟨l,c,hc,hh⟩⟩

namespace Witnesses

variable (v : Witnesses X w)

noncomputable def finite (j : ℕ) : EdgeMass := value (read (v.c j))

noncomputable def table : Table := digitize (approx v.finite)

theorem law (j : ℕ) : Law 1 (v.finite j) := (v.valid j).law

theorem grid : Grid v.table :=
  digitize_grid (blend_law (fun i => (weight_pos i).le) weight_sum v.law)
    (approx_close v.law)

theorem rate (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    (j:ℝ)+1 < score X w (visit v.table) (v.l j) := by
  have hm := fun i => (weight_pos i).le
  have hv := (div_lt_iff₀' (weight_pos j)).mp (v.high j)
  rw [show visit (read (v.c j)) = income 1 (v.finite j) from funext (visit_eq _)] at hv
  have h₁ := score_dom hp hw (hm j)
    (fun n _ => blend_dominates hm weight_sum v.law j n) (v.l j)
  have h₂ := score_dom hp hw (by norm_num : (0:ℝ) ≤ 1/32)
    (digitize_dom (approx_close v.law)) (v.l j)
  unfold table
  linarith

theorem diverges (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    ¬ Converges X w (visit v.table) := by
  intro h
  obtain ⟨C,_,hc⟩ := (converges_iff hw (visit_pos _)).mp h
  obtain ⟨j,hj⟩ := exists_nat_gt C
  linarith [v.rate hp hw j,hc (v.l j)]

end Witnesses

/-- A divergent grid is assembled from any successful sequence of finite searches. -/
theorem assembly (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    ¬ Valid X w ↔ ∃ v : Witnesses X w, Grid v.table ∧
      (∀ j : ℕ, (j:ℝ)+1 < score X w (visit v.table) (v.l j)) ∧
      ¬ Converges X w (visit v.table) := by
  constructor
  · intro h
    obtain ⟨v⟩ := witnesses hm hp hw h
    exact ⟨v,v.grid,v.rate hp hw,v.diverges hp hw⟩
  · rintro ⟨v,hv,_,h⟩ ht
    exact h (((series_iff hm hp hw).mp ht).grids _ hv)

end PrimitiveGrowth.Flow

end
