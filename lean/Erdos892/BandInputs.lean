module

public import Erdos892.CheapBands
public import Erdos892.ThinWindow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two increasing inputs with arbitrarily long density intervals
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

open scoped Classical

noncomputable def numbers (M : ℕ → ℕ) := Nat.nth (Band M)

def PowerBand (M : ℕ → ℕ) (d : ℕ) : Prop := Band M (2^d)

noncomputable def exponents (M : ℕ → ℕ) := Nat.nth (PowerBand M)

variable {M : ℕ → ℕ} {x : ℕ}

theorem inner (M : ℕ → ℕ) (j : ℕ) (hx : x ∈ Icc (2*M j) (2*M j*j))
    {u : ℕ} (hu : x ≤ 2*u) (hu' : u ≤ x) : Band M u := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  refine ⟨j,by omega,hu'.trans (hr.trans ?_)⟩
  unfold span
  nlinarith

theorem floor_two (hx : 0 < x) :
    x ≤ 2 * (2^(Nat.log 2 x)) ∧ 2^(Nat.log 2 x) ≤ x := by
  refine ⟨?_,Nat.pow_log_le_self 2 hx.ne'⟩
  simpa only [pow_succ,mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le

theorem band_large (hm : ∀ j, 2 ≤ M j) (N : ℕ) :
    ∃ x, Band M x ∧ N < x := by
  refine ⟨span N * M N,⟨N,Nat.le_mul_of_pos_left _ (span_pos _),le_rfl⟩,?_⟩
  have h := hm N
  exact lt_of_lt_of_le (by unfold span; omega : N < span N)
    (Nat.le_mul_of_pos_right _ (by omega))

theorem powers_large (hm : ∀ j, 2 ≤ M j) (N : ℕ) :
    ∃ d, PowerBand M d ∧ N < d := by
  let j := 2^(N+1)
  have h : 0 < j := by unfold j; positivity
  have hj : 0 < M j := lt_of_lt_of_le (by decide) (hm j)
  let x := 2*M j*j
  have hp : 0 < x := by unfold x; positivity
  have hx : x ∈ Icc (2*M j) (2*M j*j) :=
    mem_Icc.mpr ⟨Nat.le_mul_of_pos_right _ h,le_rfl⟩
  refine ⟨Nat.log 2 x,inner M j hx (floor_two hp).1 (floor_two hp).2,?_⟩
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp.ne').mpr
    (Nat.le_mul_of_pos_left j (by positivity))

theorem band_infinite (hm : ∀ j, 2 ≤ M j) : (Set.ofPred (Band M)).Infinite :=
  Set.infinite_of_forall_exists_gt (band_large hm)

theorem powers_infinite (hm : ∀ j, 2 ≤ M j) : (Set.ofPred (PowerBand M)).Infinite :=
  Set.infinite_of_forall_exists_gt (powers_large hm)

theorem numbers_strict (hm : ∀ j, 2 ≤ M j) : StrictMono (numbers M) :=
  Nat.nth_strictMono (band_infinite hm)

theorem exponents_strict (hm : ∀ j, 2 ≤ M j) : StrictMono (exponents M) :=
  Nat.nth_strictMono (powers_infinite hm)

theorem numbers_mem (hm : ∀ j, 2 ≤ M j) (i : ℕ) : Band M (numbers M i) :=
  Nat.nth_mem_of_infinite (band_infinite hm) i

theorem dyadic_mem (hm : ∀ j, 2 ≤ M j) (i : ℕ) : Band M (dyadic (exponents M) i) :=
  Nat.nth_mem_of_infinite (powers_infinite hm) i

theorem band_lower (hm : ∀ j, 2 ≤ M j) (hx : Band M x) : 2 ≤ x := by
  obtain ⟨j,hl,_⟩ := hx
  exact (hm j).trans hl

theorem numbers_pos (hm : ∀ j, 2 ≤ M j) (i : ℕ) : 0 < numbers M i :=
  lt_of_lt_of_le (by decide) (band_lower hm (numbers_mem hm i))

theorem exponents_pos (hm : ∀ j, 2 ≤ M j) (i : ℕ) : 0 < exponents M i := by
  have h := band_lower hm (dyadic_mem hm i)
  by_contra! he
  simp [dyadic,Nat.eq_zero_of_le_zero he] at h

theorem numbers_samples (hm : ∀ j, 2 ≤ M j) :
    Samples (numbers M) (fun _ => 1) := by
  refine ⟨numbers_strict hm,fun _ => zero_le_one,fun i => ?_⟩
  have h : i ≤ numbers M i := (numbers_strict hm).id_le i
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (show i+1 ≤ 2 * numbers M i by have := numbers_pos hm i; omega)

theorem dyadic_samples {n : ℕ → ℕ} (hn : StrictMono n) :
    Samples (dyadic n) (fun i => (dyadic n i:ℝ)) := by
  refine ⟨fun _ _ h => Nat.pow_lt_pow_right (by decide) (hn h),fun _ => Nat.cast_nonneg _,?_⟩
  intro i
  induction i with
  | zero => simp; linarith
  | succ i ih =>
    have hh : 2 * dyadic n i ≤ dyadic n (i+1) := by
      unfold dyadic
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (hn (Nat.lt_succ_self i))
    rw [sum_range_succ]
    have hr : 2 * (dyadic n i:ℝ) ≤ (dyadic n (i+1):ℝ) := by exact_mod_cast hh
    linarith

theorem rank_interior (M : ℕ → ℕ) (j : ℕ) (hx : x ∈ Icc (2*M j) (2*M j*j)) :
    ∃ i, numbers M i = x ∧ x ≤ 2*i := by
  refine ⟨Nat.count (Band M) x,Nat.nth_count (inner M j hx (by omega) le_rfl),?_⟩
  have hi : Ico (M j) x ⊆ (range x).filter (Band M) := by
    intro u hu
    obtain ⟨hl,hr⟩ := mem_Ico.mp hu
    have ht : x ≤ span j * M j := by
      have hb := (mem_Icc.mp hx).2
      unfold span
      nlinarith
    exact mem_filter.mpr ⟨mem_range.mpr hr,⟨j,hl,hr.le.trans ht⟩⟩
  have hc := card_le_card hi
  rw [Nat.card_Ico] at hc
  have hl := (mem_Icc.mp hx).1
  refine le_trans (by omega : x ≤ 2*(x-M j)) (Nat.mul_le_mul_left _ ?_)
  rw [Nat.count_eq_card_filter_range]
  exact hc

theorem power_interior (M : ℕ → ℕ) (j : ℕ) (hm : ∀ j, 2 ≤ M j)
    (hx : x ∈ Icc (2*M j) (2*M j*j)) :
    ∃ i, dyadic (exponents M) i ≤ x ∧ x ≤ 2 * dyadic (exponents M) i := by
  have hp : 0 < x := by have := (mem_Icc.mp hx).1; have := hm j; omega
  have he : PowerBand M (Nat.log 2 x) := inner M j hx (floor_two hp).1 (floor_two hp).2
  refine ⟨Nat.count (PowerBand M) (Nat.log 2 x),?_⟩
  rw [dyadic,exponents,Nat.nth_count he]
  exact (floor_two hp).symm

end PrimitiveGrowth.Flow.Caps

end
