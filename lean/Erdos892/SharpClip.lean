module

public import Erdos892.LinearRows
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A nonlinear bound for truncating the horizon of the linear test

The terminal interval contributes exactly ceil(N/2) units of mass.
One early constraint already supplies t units at N. If no constraint
is early we may use the entire terminal interval.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.GrowthLP

open PeakLP

def capacity (N : ℕ) := N - N/2

def topSet (N : ℕ) : Set ℕ := {m : ℕ | N < 2*m ∧ m ≤ N}

theorem capacity_pos {N : ℕ} (hN : 0 < N) : 0 < capacity N := by unfold capacity;omega

theorem top_count (N : ℕ) : (trunc (topSet N) N).card = capacity N := by
  have h : trunc (topSet N) N = Ioc (N/2) N := by
    ext a
    simp only [mem_trunc,topSet,Set.mem_ofPred_eq,mem_Ioc]
    omega
  rw [h,Nat.card_Ioc]
  rfl

theorem top_plan (N : ℕ) :
    ∃ g v, Plan g v ∧ ∑ n ∈ Icc 1 N, g n = (capacity N:ℝ) := by
  obtain ⟨g,v,hg,he⟩ := from_set (upper_half N).1
  exact ⟨g,v,hg,(he N).trans (congrArg Nat.cast (top_count N))⟩

noncomputable def blend (a b : ℝ) (f g : ℕ → ℝ) (n : ℕ) :=
  (a * f n + b * g n) / (a+b)

theorem plan_blend {f z g w : ℕ → ℝ} (hf : Plan f z) (hg : Plan g w)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Plan (blend a b f g) (blend a b z w) := by
  have hp : 0 < a+b := by positivity
  constructor
  · intro n hn
    obtain ⟨hf1,hf2,hf3⟩ := hf.box n hn
    obtain ⟨hg1,hg2,hg3⟩ := hg.box n hn
    unfold blend
    exact ⟨by positivity,div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hf2 ha.le)
        (mul_le_mul_of_nonneg_left hg2 hb)) hp.le,
      (div_le_one hp).mpr (by nlinarith)⟩
  · intro m n hm hl hd
    unfold blend
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith [mul_le_mul_of_nonneg_left (hf.step _ _ hm hl hd) ha.le,
      mul_le_mul_of_nonneg_left (hg.step _ _ hm hl hd) hb]

theorem blend_sum (a b : ℝ) (f g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, blend a b f g n =
      (a * ∑ n ∈ Icc 1 N, f n + b * ∑ n ∈ Icc 1 N, g n) / (a+b) := by
  unfold blend
  rw [← sum_div,sum_add_distrib,← mul_sum,← mul_sum]

noncomputable def portion (l N : ℕ) (t : ℝ) : ℝ :=
  ((capacity N:ℝ) * t) / ((capacity N:ℝ) + l*t)

variable {N M l : ℕ} {b : ℕ → ℕ} {t : ℝ}

theorem portion_pos (hN : 0 < N) (ht : 0 < t) : 0 < portion l N t := by
  have := capacity_pos hN
  unfold portion
  positivity

theorem portion_le (hN : 0 < N) (ht : 0 ≤ t) : portion l N t ≤ t := by
  have := capacity_pos hN
  rw [portion,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (sq_nonneg t)]

theorem clip_portion (hN : 0 < N) (ht : 0 < t) (hu : t ≤ 1)
    (h : Trial b l M t) : Trial b l N (portion l N t) := by
  obtain ⟨f,z,hf,hq⟩ := trial_iff.mp h
  obtain ⟨g,v,hg,hgN⟩ := top_plan N
  have hw : 0 < (capacity N:ℝ) := by exact_mod_cast capacity_pos hN
  have hp : 0 < (capacity N:ℝ) + l*t := by positivity
  have hle {i : ℕ} (hi : i ≤ l) :
      portion l N t * ((i:ℝ)+1) ≤ portion l N t * ((l:ℝ)+1) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hi) (portion_pos hN ht).le
  by_cases he : ∃ j ≤ l, b j ≤ N
  · obtain ⟨j,hj,hjN⟩ := he
    have hj' := (hq j hj).trans (mono_sum hf ((min_le_left _ _).trans hjN))
    have hm : t ≤ ∑ n ∈ Icc 1 N, f n := by
      nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) j)]
    refine trial_iff.mpr ⟨_,_,plan_blend hf hg hw
      (by positivity : 0 ≤ (l:ℝ)*t),fun i hi => ?_⟩
    rw [blend_sum]
    by_cases he' : b i ≤ N
    · have ha := (hq i hi).trans (mono_sum hf (min_le_left _ _))
      rw [min_eq_left he',portion,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      linarith [mul_le_mul_of_nonneg_left ha hw.le,
        mul_nonneg (show 0 ≤ (l:ℝ)*t by positivity) (nonneg_sum hg (b i))]
    · refine (hle hi).trans ?_
      rw [min_eq_right (by omega : N ≤ b i),hgN,portion,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      linarith [mul_le_mul_of_nonneg_left hm hw.le]
  · refine trial_iff.mpr ⟨g,v,hg,fun i hi => (hle hi).trans ?_⟩
    have hbi : N ≤ b i := le_of_not_ge fun h => he ⟨i,hi,h⟩
    rw [min_eq_right hbi,hgN,portion,div_mul_eq_mul_div,div_le_iff₀ hp]
    have hw1 : 1 ≤ (capacity N:ℝ) := by exact_mod_cast capacity_pos hN
    linarith [mul_le_mul_of_nonneg_left (hu.trans hw1) hw.le]

/-- Nonlinear clipping inequality, valid with no ordering assumption on b. -/
theorem clip_exact (b : ℕ → ℕ) (l M : ℕ) (hN : 0 < N) :
    portion l N (optimum b l M) ≤ optimum b l N := by
  let r := optimum b l M
  let s := optimum b l N
  let w := (capacity N:ℝ)
  have hr : 0 ≤ r := (level_bounded _).1
  have hs : 0 ≤ s := (level_bounded _).1
  have hw : 0 < w := by unfold w;exact_mod_cast capacity_pos hN
  have hle : r * (w-l*s) ≤ w*s := by
    by_cases hp : 0 < w-l*s
    · apply (le_div_iff₀ hp).mp
      apply optimum_le (by positivity)
      intro t ht hu h
      have hu' : portion l N t ≤ s := le_level (portion_pos hN ht)
        ((portion_le hN ht.le).trans hu) (clip_portion hN ht hu h)
      rw [le_div_iff₀ hp]
      change w*t/(w+l*t) ≤ s at hu'
      rw [div_le_iff₀ (by positivity)] at hu'
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hp)).trans
        (mul_nonneg hw.le hs)
  change w*r/(w+l*r) ≤ s
  rw [div_le_iff₀ (by positivity)]
  linarith

noncomputable def retention (l N : ℕ) : ℝ :=
  (capacity N:ℝ) / ((capacity N:ℝ)+l)

theorem retention_pos (l : ℕ) (hN : 0 < N) : 0 < retention l N := by
  have := capacity_pos hN
  unfold retention
  positivity

theorem clip_factor (b : ℕ → ℕ) (l M : ℕ) (hN : 0 < N) :
    retention l N * optimum b l M ≤ optimum b l N := by
  refine le_trans ?_ (clip_exact b l M hN)
  have hr : 0 ≤ optimum b l M ∧ optimum b l M ≤ 1 := level_bounded _
  have hw : 0 < (capacity N:ℝ) := by exact_mod_cast capacity_pos hN
  rw [retention,div_mul_eq_mul_div,portion]
  exact div_le_div_of_nonneg_left (mul_nonneg hw.le hr.1)
    (add_pos_of_pos_of_nonneg hw (mul_nonneg (Nat.cast_nonneg _) hr.1))
    (by nlinarith [Nat.cast_nonneg (α := ℝ) l])

theorem clip_third (b : ℕ → ℕ) (l M : ℕ) :
    optimum b l M / 3 ≤ score b l := by
  refine le_trans ?_ (clip_factor b l M (Nat.succ_pos l))
  have hh : (1:ℝ)/3 ≤ retention l (l+1) := by
    have hp := capacity_pos (Nat.succ_pos l)
    have h : l ≤ 2 * capacity (l+1) := by unfold capacity;omega
    rw [retention,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [show (l:ℝ) ≤ 2*capacity (l+1) by exact_mod_cast h]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using hh) (level_bounded _).1

end PrimitiveGrowth.GrowthLP

end
