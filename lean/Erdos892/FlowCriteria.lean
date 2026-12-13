module

public import Erdos892.FlowSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series criteria for growth and prescribed density
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

variable {X : ℕ → ℕ} {w : ℕ → ℝ}

theorem quota_one (i : ℕ) : quota (fun _ => 1) i = (i:ℝ)+1 := by simp [quota]

/-- Repetitions of deadlines are allowed. -/
theorem growth_valid (hm : Monotone X) (hp : ∀ i, 0 < X i) :
    HasMajorant X ↔ Valid X (fun _ => 1) := by
  constructor
  · intro h
    obtain ⟨t,ht,f,z,hf,hq⟩ := (GrowthLP.unbounded_criterion X hp).mp h
    refine ⟨t,ht,fun l => ⟨f,z,⟨fun n hn => hf.box n (mem_Icc.mp hn).1,
      fun a b ha hl _ hd => hf.step a b ha hl hd⟩,fun i _ => ?_⟩⟩
    rw [quota_one]
    exact hq i
  · rintro ⟨t,ht,h⟩
    obtain ⟨D,hD,hd⟩ := round_expand (1/t) (by positivity)
    refine GrowthLP.from_finite hD (fun l => ?_)
    obtain ⟨f,z,hf,hq⟩ := h l
    obtain ⟨u,v,hu,he⟩ := PeakLP.extend hf
    obtain ⟨A,ha,hA⟩ := hd u v hu
    refine ⟨A,ha,fun i hi => ?_⟩
    have h' := hq i hi
    rw [quota_one,he _ (hm hi)] at h'
    have h'' : (i:ℝ)+1 ≤ ((trunc A (D*X i)).card:ℝ) := by
      refine le_trans ?_ (hA _ (hp i))
      rw [one_div,le_inv_mul_iff₀ ht]
      exact h'
    exact h''

theorem quota_last (hw : ∀ i, 0 ≤ w i) (i : ℕ) : w i ≤ quota w i := by
  rw [quota,sum_range_succ]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => hw i)

theorem quota_double (hd : ∀ i, 2 * w i ≤ w (i+1)) (hw : ∀ i, 0 ≤ w i) (i : ℕ) :
    quota w i ≤ 2*w i := by
  induction i with
  | zero => simp only [quota,Nat.zero_add,sum_range_one]; linarith [hw 0]
  | succ i ih =>
    rw [quota,sum_range_succ]
    unfold quota at ih
    linarith [hd i]

theorem dyadic_double (n : ℕ → ℕ) (hn : StrictMono n) (i : ℕ) :
    2 * (dyadic n i : ℝ) ≤ (dyadic n (i+1) : ℝ) := by
  have h : (2:ℕ) * dyadic n i ≤ dyadic n (i+1) := by
    rw [dyadic,dyadic,mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (hn (Nat.lt_succ_self i))
  exact_mod_cast h

theorem density_valid (hd : ∀ i, 2*(X i:ℝ) ≤ (X (i+1):ℝ)) :
    PeakLP.Test X ↔ Valid X (fun i => X i) := by
  have hw : ∀ i, (0:ℝ) ≤ X i := fun i => Nat.cast_nonneg _
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨t/2,by positivity,fun l => ?_⟩
    obtain ⟨f,z,hf,hq⟩ := h l
    refine ⟨f,z,hf,fun i hi => le_trans ?_ (hq i hi)⟩
    have hh := mul_le_mul_of_nonneg_left (quota_double hd hw i) ht.le
    linarith
  · rintro ⟨t,ht,h⟩
    refine ⟨t,ht,fun l => ?_⟩
    obtain ⟨f,z,hf,hq⟩ := h l
    exact ⟨f,z,hf,fun i hi =>
      (mul_le_mul_of_nonneg_left (quota_last hw i) ht.le).trans (hq i hi)⟩

theorem growth_flows (hm : Monotone X) (hp : ∀ i, 0 < X i) :
    HasMajorant X ↔ EveryFlow X (fun _ => 1) :=
  (growth_valid hm hp).trans (series_iff hm hp (fun _ => zero_le_one))

theorem density_flows (n : ℕ → ℕ) (hn : StrictMono n) (hp : ∀ i, 0 < n i) :
    DenseAt (dyadic n) ↔ EveryFlow (dyadic n) (fun i => dyadic n i) :=
  (PeakLP.dyadic_criterion n hn hp).trans ((density_valid (dyadic_double n hn)).trans
    (series_iff (dyadic_mono hn.monotone) (dyadic_pos n) (fun _ => Nat.cast_nonneg _)))

/-- A common theorem for arbitrary increments, including repeated cutoffs. -/
theorem quota_flows (hm : Monotone X) (hp : ∀ i, 2 ≤ X i) (hw : ∀ i, 0 ≤ w i) :
    (∃ c : ℝ, 0 < c ∧ Meets X (fun i => c * quota w i)) ↔ EveryFlow X w :=
  (quota_criterion X (quota w) hm hp).trans
    (series_iff hm (fun i => lt_of_lt_of_le (by decide : 0 < 2) (hp i)) hw)

end PrimitiveGrowth.Flow

end
