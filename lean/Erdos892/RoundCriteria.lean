module

public import Erdos892.RoundAnchor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary linear program for growth

The horizon N is an explicit parameter. Use N = l + 1 for an input
prefix indexed by 0 through l. At a cutoff larger than N use N itself.
The same program works for a nonmonotone list of positive deadlines.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.GrowthLP

open PeakLP

def Trial (b : ℕ → ℕ) (l N : ℕ) (t : ℝ) : Prop :=
  ∃ f z : ℕ → ℝ, Feasible N f z ∧
    ∀ i ≤ l, t * ((i:ℝ)+1) ≤ ∑ u ∈ Icc 1 (min (b i) N), f u

noncomputable def optimum (b : ℕ → ℕ) (l N : ℕ) : ℝ := level (Trial b l N)

noncomputable def score (b : ℕ → ℕ) (l : ℕ) : ℝ := optimum b l (l+1)

noncomputable def raw (b : ℕ → ℕ) (l : ℕ) : ℝ := optimum b l (b l)

variable {b : ℕ → ℕ} {l N M : ℕ} {t c : ℝ} {f z : ℕ → ℝ}

theorem trial_iff : Trial b l N t ↔
    ∃ f z : ℕ → ℝ, Plan f z ∧
      ∀ i ≤ l, t * ((i:ℝ)+1) ≤ ∑ u ∈ Icc 1 (min (b i) N), f u := by
  constructor
  · rintro ⟨f,z,hf,hq⟩
    obtain ⟨g,v,hg,he⟩ := extend hf
    exact ⟨g,v,hg,fun i hi => (hq i hi).trans_eq (he _ (min_le_right _ _))⟩
  · rintro ⟨f,z,hf,hq⟩
    exact ⟨f,z,⟨fun n hn => hf.box n (mem_Icc.mp hn).1,
      fun a d ha hl _ => hf.step a d ha hl⟩,hq⟩

theorem mono_sum (hf : Plan f z) (h : M ≤ N) :
    ∑ u ∈ Icc 1 M, f u ≤ ∑ u ∈ Icc 1 N, f u :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
    (fun _ hu _ => hf.nonneg (mem_Icc.mp hu).1)

theorem nonneg_sum (hf : Plan f z) (M : ℕ) : 0 ≤ ∑ u ∈ Icc 1 M, f u :=
  sum_nonneg fun _ hu => hf.nonneg (mem_Icc.mp hu).1

theorem mix {g v : ℕ → ℝ} (hf : Plan f z) (hg : Plan g v) :
    Plan (fun u => (f u + g u)/2) (fun u => (z u + v u)/2) := by
  constructor
  · intro n hn
    obtain ⟨ha,hb,hc⟩ := hf.box n hn
    obtain ⟨hd,he,hk⟩ := hg.box n hn
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro a d ha hl hd
    linarith [hf.step _ _ ha hl hd,hg.step _ _ ha hl hd]

theorem optimum_le (hc : 0 ≤ c) (h : ∀ t, 0 < t → t ≤ 1 → Trial b l N t → t ≤ c) :
    optimum b l N ≤ c := by
  unfold optimum level
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  intro t ht
  rcases ht with rfl|⟨hp,hu,ht⟩
  · exact hc
  · exact h _ hp hu ht

theorem monotone (h : M ≤ N) : optimum b l M ≤ optimum b l N := by
  refine optimum_le (level_bounded _).1 (fun t hp hu ht => le_level hp hu ?_)
  obtain ⟨f,z,hf,hq⟩ := trial_iff.mp ht
  exact trial_iff.mpr ⟨f,z,hf,fun i hi => (hq i hi).trans
    (mono_sum hf (min_le_min le_rfl h))⟩

theorem upper_half (N : ℕ) :
    Primitive {m : ℕ | N < 2*m ∧ m ≤ N} ∧
      (N:ℝ) ≤ 2 * ((trunc {m : ℕ | N < 2*m ∧ m ≤ N} N).card:ℝ) := by
  constructor
  · constructor
    · rintro a ⟨ha,_⟩
      omega
    · rintro a ⟨ha,_⟩ d ⟨_,hd⟩ h
      exact (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)).symm
  · have he : trunc {m : ℕ | N < 2*m ∧ m ≤ N} N = Ioc (N/2) N := by
      ext m
      simp only [mem_trunc,Set.mem_ofPred_eq,mem_Ioc]
      omega
    rw [he,Nat.card_Ioc]
    exact_mod_cast (show N ≤ 2*(N-N/2) by omega)

theorem clip_trial (hu : t ≤ 1) (ht : Trial b l N t) : Trial b l (l+1) (t/4) := by
  obtain ⟨f,z,hf,hq⟩ := trial_iff.mp ht
  obtain ⟨hs,hsize⟩ := upper_half (l+1)
  obtain ⟨g,v,hg,he⟩ := from_set hs
  refine trial_iff.mpr ⟨_,_,mix hf hg,fun i hi => ?_⟩
  rw [← sum_div, sum_add_distrib]
  by_cases h : b i ≤ l+1
  · rw [min_eq_left h]
    have hq' := (hq i hi).trans (mono_sum hf (min_le_left _ _))
    linarith [nonneg_sum hf (b i), nonneg_sum hg (b i)]
  · rw [min_eq_right (by omega),he]
    have hi' : (i:ℝ) + 1 ≤ (↑(l+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hi
    have ht' := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ (i:ℝ)+1) hu
    linarith [nonneg_sum hf (l+1)]

theorem clipping (b : ℕ → ℕ) (l N : ℕ) : optimum b l N / 4 ≤ score b l := by
  have hl : 0 ≤ score b l := (level_bounded _).1
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  refine optimum_le (by positivity) (fun t ht hu h => ?_)
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp
    (le_level (by positivity) (by linarith : t/4 ≤ 1) (clip_trial hu h))

theorem clipped_comparison (b : ℕ → ℕ) (hb : StrictMono b)
    (hp : ∀ i, 0 < b i) (l : ℕ) : raw b l / 4 ≤ score b l ∧ score b l ≤ raw b l := by
  refine ⟨clipping _ _ _,monotone ?_⟩
  induction l with
  | zero => exact hp 0
  | succ l ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hb (Nat.lt_succ_self _)))

theorem mix_one (h : Plan f z) :
    ∃ g v : ℕ → ℝ, Plan g v ∧ ∀ X : ℕ, 0 < X →
      (∑ u ∈ Icc 1 X, f u) + 1 ≤ 2 * ∑ u ∈ Icc 1 X, g u := by
  have hs : Primitive {1} := by
    simp [Primitive]
  obtain ⟨a,r,ha,he⟩ := from_set hs
  refine ⟨_,_,mix h ha,fun X hx => ?_⟩
  have h1 : 1 ∈ trunc {1} X := mem_trunc.mpr ⟨⟨le_rfl,hx⟩,rfl⟩
  have hl : (1:ℝ) ≤ (trunc {1} X).card := by
    exact_mod_cast (show 1 ≤ (trunc {1} X).card from card_pos.mpr ⟨1,h1⟩)
  rw [← sum_div, sum_add_distrib, he]
  linarith

theorem plan_of_majorant (r : Sparse.Rounds Set.univ) (hp : ∀ i, 0 < b i)
    (h : HasMajorant b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ f z : ℕ → ℝ, Plan f z ∧
      ∀ i : ℕ, t * ((i:ℝ)+1) ≤ ∑ u ∈ Icc 1 (b i), f u := by
  obtain ⟨a,ha,D,hd,hu⟩ := growth_iff_nat.mp h
  let A := Set.range a
  obtain ⟨f,z,hf,he⟩ := from_set (primitive_range ha)
  obtain ⟨c,hc,hh⟩ := r.contract D hd
  obtain ⟨B,hB,hcB⟩ := hh f z hf
  obtain ⟨g,v,hg,heB⟩ := from_set hB
  obtain ⟨g',v',hg',hm⟩ := mix_one hg
  let δ := min 1 (min c (1/(D:ℝ)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hc (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  refine ⟨δ/2,by positivity,by linarith,g',v',hg',fun i => ?_⟩
  have hAi : i+1 ≤ (trunc A (D*b i)).card := trunc_range_lower ha (hu i)
  have hreal : (i:ℝ)+1 ≤ (trunc A (D*b i)).card := by exact_mod_cast hAi
  have hnon : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
  have hm' := hm (b i) (hp i)
  by_cases hb : 2 ≤ b i
  · have hc' := hcB _ hb
    rw [he] at hc'
    have hδc : δ ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
    have hle := mul_le_mul hδc hreal hnon hc.le
    rw [heB] at hm'
    unfold A at hle
    linarith
  · have he1 : b i = 1 := by have := hp i;omega
    have hx := (card_le_card (trunc_subset (A := A) (x := D*b i)))
    rw [Nat.card_Icc,Nat.add_sub_cancel,he1,mul_one] at hx
    rw [he1,mul_one] at hAi
    have hi : (i:ℝ)+1 ≤ D := by exact_mod_cast hAi.trans hx
    have hδD : δ ≤ 1/(D:ℝ) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hle := (mul_le_mul_of_nonneg_left hi hδ.le).trans
      ((le_div_iff₀ (show (0:ℝ) < D by exact_mod_cast hd)).mp hδD)
    linarith [nonneg_sum hg (b i)]

theorem necessary (r : Sparse.Rounds Set.univ) (hp : ∀ i, 0 < b i)
    (h : HasMajorant b) : Uniform (score b) := by
  obtain ⟨t,ht,hu,f,z,hf,hq⟩ := plan_of_majorant r hp h
  refine ⟨t/4,by positivity,fun l => ?_⟩
  let N := (range (l+1)).sup b
  have he : Trial b l N t := by
    refine trial_iff.mpr ⟨f,z,hf,fun i hi => ?_⟩
    have hle : b i ≤ N := le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [min_eq_left hle]
    exact hq i
  exact le_level (by positivity) (by linarith) (clip_trial hu he)

theorem from_finite {D : ℕ} (hD : 0 < D)
    (h : ∀ l : ℕ, ∃ A : Set ℕ, Primitive A ∧
      ∀ i ≤ l, (i:ℝ)+1 ≤ ((trunc A (D * b i)).card:ℝ)) : HasMajorant b := by
  obtain ⟨A,ha,hA⟩ := compact (X := fun i => D * b i) (q := fun i => (i:ℝ)+1) h
  have he (i : ℕ) : i+1 ≤ (trunc A (D*b i)).card := by
    exact_mod_cast (show (i:ℝ)+1 ≤ ((trunc A (D*b i)).card:ℝ) from hA i)
  obtain ⟨a,ha',hu⟩ := sequence_of_lower ha he
  exact growth_iff_nat.mpr ⟨a,ha',D,hD,hu⟩

theorem sufficient (r : Sparse.Rounds Set.univ) (hp : ∀ i, 0 < b i)
    (h : Often (score b)) : HasMajorant b := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨D,hD,hr⟩ := r.expand (2/c) (by positivity)
  refine from_finite hD (fun l => ?_)
  obtain ⟨k,hk,hl⟩ := h l
  obtain ⟨t,ht,_,htrial⟩ := trial_of_level (R := Trial b k (k+1)) hc hl
  obtain ⟨f,z,hf,hq⟩ := trial_iff.mp htrial
  obtain ⟨A,ha,hA⟩ := hr f z hf
  refine ⟨A,ha,fun i hi => ?_⟩
  have hle := (hq i (hi.trans hk)).trans (mono_sum hf (min_le_left _ _))
  have hs : ((i:ℝ)+1) ≤ (trunc A (D * b i)).card := by
    refine le_trans ?_ (hA (b i) (hp i))
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    have hh := mul_le_mul_of_nonneg_right ht.le
      (show (0:ℝ) ≤ (i:ℝ)+1 by positivity)
    linarith
  exact hs

theorem clipped_iff (r : Sparse.Rounds Set.univ) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ Uniform (score b) :=
  ⟨necessary r hp,fun h => sufficient r hp h.often⟩

theorem raw_iff (r : Sparse.Rounds Set.univ) (hb : StrictMono b) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ Uniform (raw b) := by
  rw [clipped_iff r hp]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun l => (h l).trans (clipped_comparison b hb hp l).2⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c/4,by positivity,fun l => (div_le_div_of_nonneg_right (h l)
      (by norm_num : (0:ℝ) ≤ 4)).trans (clipped_comparison b hb hp l).1⟩

end PrimitiveGrowth.GrowthLP

end
