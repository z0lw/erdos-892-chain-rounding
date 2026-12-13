module

public import Erdos892.GridCompletion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrarily accurate positive integer flows with a larger source
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

/-- Add K units of the given flow, reserving one source unit for rounding. -/
noncomputable def refineGrid (K : ℕ) (e : EdgeMass) : Table :=
  fun a n => 2 + ⌊(n:ℝ)^2 * (K * e a n)⌋₊

theorem refineGrid_pos (K : ℕ) (e : EdgeMass) (a n : ℕ) : 1 ≤ refineGrid K e a n :=
  (show (1:ℕ) ≤ 2 by decide).trans (Nat.le_add_right _ _)

variable {e : EdgeMass} {a n : ℕ}

theorem refined_lower (K : ℕ) (e : EdgeMass) (ha : Arc a n) :
    (K:ℝ) * e a n + 1/(n:ℝ)^2 ≤ value (refineGrid K e) a n := by
  have hh := Nat.lt_floor_add_one ((n:ℝ)^2 * (K * e a n))
  have hn : 0 < (n:ℝ) := by exact_mod_cast ha.pos
  unfold value refineGrid
  rw [Nat.cast_add,Nat.cast_ofNat,le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem refined_upper (he : Law 1 e) (K : ℕ) (ha : Arc a n) :
    value (refineGrid K e) a n ≤ (K:ℝ) * e a n + 2/(n:ℝ)^2 := by
  have hh := Nat.floor_le (show 0 ≤ (n:ℝ)^2 * (K * e a n) by
    have := he.pos _ _ ha
    positivity)
  have hn : 0 < (n:ℝ) := by exact_mod_cast ha.pos
  unfold value refineGrid
  rw [Nat.cast_add,Nat.cast_ofNat,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem refined_income (K : ℕ) (e : EdgeMass) (hn : 0 < n) :
    (K:ℝ) * income 1 e n + 1/(n:ℝ)^2 ≤ income (K+1) (value (refineGrid K e)) n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|he
  · subst n
    rw [income_one,income_one]
    norm_num
  rw [income_gt _ _ he,income_gt _ _ he,mul_sum]
  obtain ⟨a,ha⟩ := pred_exists he
  have hh : 1/(n:ℝ)^2 ≤ ∑ _u ∈ pred n, 1/(n:ℝ)^2 :=
    single_le_sum (f := fun _ => 1/(n:ℝ)^2) (fun _ _ => by positivity) ha
  refine (add_le_add le_rfl hh).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hu => refined_lower K e (mem_pred.mp hu)

theorem refined_law (he : Law 1 e) (K : ℕ) : Law (K+1) (value (refineGrid K e)) := by
  refine ⟨by positivity,fun _ _ _ => by unfold value; positivity,fun a ha N => ?_⟩
  have h := sum_le_sum (s := succ a N) (fun _ hn => refined_upper he K (mem_succ.mp hn).1)
  rw [sum_add_distrib,← mul_sum] at h
  refine h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (he.spend a ha N) (Nat.cast_nonneg _)) ?_).trans
      (refined_income K e ha))
  have hb := mul_le_mul_of_nonneg_left (successor_bound ha N) (show (0:ℝ) ≤ 2 by norm_num)
  rw [mul_sum] at hb
  simp_rw [← mul_div_assoc,mul_one] at hb
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))

structure ExactGrid (S : ℕ) (g : Table) : Prop where
  source : 0 < S
  positive : ∀ a n, Arc a n → 1 ≤ g a n
  full : Full S g

theorem refined_grid (he : Law 1 e) (K : ℕ) :
    ∃ g : Table, ExactGrid (K+1) g ∧
      ∀ n, 0 < n → K * income 1 e n ≤ income ((K:ℝ)+1) (value g) n := by
  let h := refineGrid K e
  refine ⟨completeAt (K+1) 0 h,⟨Nat.succ_pos _,fun a n _ =>
    (refineGrid_pos K e a n).trans (completeAt_ge _ 0 h _ _),?_⟩,fun n hn => ?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    exact (refined_law he K).saturate 0
  · exact (le_add_of_nonneg_right (by positivity)).trans
      ((refined_income K e hn).trans (complete_credit (K+1) 0 h n))

variable {g : Table} {S : ℕ}

theorem ExactGrid.law (hg : ExactGrid S g) : Law S (value g) := by
  refine ⟨Nat.cast_nonneg _,fun _ _ _ => by unfold value; positivity,fun a ha N => ?_⟩
  have hh := hg.full a ha
  have hb := hh.summable.sum_le_tsum (succ a N) (fun n _ => line_nonneg _ _ n)
  refine le_trans ?_ (hb.trans_eq hh.tsum_eq)
  exact sum_le_sum fun n hn => le_of_eq (by
    rw [line,ite_eq_left (mem_succ.mp hn).1]; rfl)

noncomputable def credit (S : ℕ) (g : Table) (n : ℕ) : ℕ :=
  if n = 1 then S else ∑ a ∈ pred n, g a n

theorem credit_eq (S : ℕ) (g : Table) (n : ℕ) :
    income S (value g) n = (credit S g n : ℝ) / (n:ℝ)^2 := by
  by_cases he : n = 1
  · subst n; simp [income_one,credit]
  · simp [credit,he,income,value,Nat.cast_sum,sum_div]

theorem ExactGrid.credit_pos (hg : ExactGrid S g) (hn : 0 < n) : 0 < credit S g n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|he
  · subst n; simpa [credit] using hg.source
  obtain ⟨a,ha⟩ := pred_exists he
  rw [credit,ite_eq_right he.ne']
  exact (hg.positive a n (mem_pred.mp ha)).trans
    (single_le_sum (f := fun u => g u n) (fun _ _ => Nat.zero_le _) ha)

theorem ExactGrid.credit_le (hg : ExactGrid S g) (hn : 0 < n) : credit S g n ≤ S*n^2 := by
  have h := hg.law.le_root hn
  rw [credit_eq,div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

theorem ExactGrid.strict (hg : ExactGrid S g) (hn : 0 < n) : 0 < income S (value g) n := by
  have := hg.credit_pos hn
  rw [credit_eq]
  positivity

end PrimitiveGrowth.Flow

end
