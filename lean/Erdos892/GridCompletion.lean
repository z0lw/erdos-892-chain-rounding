module

public import Erdos892.GridResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturating the grid without losing any integer allocations
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

structure Saturated (g : Table) : Prop where
  positive : ∀ a n, Arc a n → 1 ≤ g a n
  full : ∀ a, 0 < a → HasSum (line a (g a)) (visit g a)

variable {a n : ℕ} {g h : Table}

theorem Saturated.grid (hs : Saturated g) : Grid g := by
  refine ⟨hs.positive,fun a ha N => ?_⟩
  have hh := hs.full a ha
  have hb := hh.summable.sum_le_tsum (succ a N) (fun n _ => line_nonneg _ _ n)
  refine le_trans ?_ (hb.trans_eq hh.tsum_eq)
  exact sum_le_sum fun n hn => le_of_eq (by
    rw [line,ite_eq_left (mem_succ.mp hn).1]; rfl)

theorem credit_mono (R : ℝ) (hh : ∀ a n, Arc a n → g a n ≤ h a n) (n : ℕ) :
    income R (value g) n ≤ income R (value h) n := by
  rw [income,income]
  refine add_le_add le_rfl (sum_le_sum fun u hu => ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh u n (mem_pred.mp hu))) (sq_nonneg _)

theorem credit_congr (R : ℝ) (hh : ∀ u, u < a → g u a = h u a) : income R (value g) a = income R (value h) a := by
  rw [income,income]
  exact congrArg (_ + ·) (sum_congr rfl (fun u hu => by
    rw [value,value,hh _ (mem_pred.mp hu).lt]))

/-- Processing rows in increasing order ensures that every extra chip received in
a later row will also be spent in full. -/
noncomputable def completeAt (R : ℝ) (L : ℕ) (g : Table) (a : ℕ) : ℕ → ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ → ℕ) a fun a f =>
    let h := fun u => if hu : u < a then f u hu else fun _ => 0
    fun n => g a n + extra L a (income R (value h) a - total g a) n

theorem completeAt_eq (R : ℝ) (L : ℕ) (g : Table) (a : ℕ) :
    completeAt R L g a = fun n => g a n +
      extra L a (income R (value (completeAt R L g)) a - total g a) n := by
  let h := fun u => if u < a then completeAt R L g u else fun _ => 0
  have hh : income R (value h) a = income R (value (completeAt R L g)) a :=
    credit_congr R (fun u hu => by simp [h,hu])
  rw [← hh]
  unfold completeAt
  rw [Nat.strongRecOn_eq]
  rfl

theorem completeAt_ge (R : ℝ) (L : ℕ) (g : Table) (a n : ℕ) : g a n ≤ completeAt R L g a n := by
  rw [completeAt_eq]
  exact Nat.le_add_right _ _

theorem complete_credit (R : ℝ) (L : ℕ) (g : Table) (n : ℕ) :
    income R (value g) n ≤ income R (value (completeAt R L g)) n :=
  credit_mono R (fun a n _ => completeAt_ge R L _ a n) n

def Full (R : ℝ) (g : Table) : Prop :=
  ∀ a, 0 < a → HasSum (line a (g a)) (income R (value g) a)

theorem Law.saturate {R : ℝ} (hg : Law R (value g)) (L : ℕ) : Full R (completeAt R L g) := by
  intro a ha
  have hle := (hg.total_le ha).trans (complete_credit R L g a)
  have hs := (hg.has_total ha).add (spend_extra L ha (sub_nonneg.mpr hle))
  rw [add_sub_cancel] at hs
  rw [completeAt_eq R L g a,line_add]
  exact hs

noncomputable abbrev complete := completeAt 1 0

theorem complete_visit (g : Table) (n : ℕ) : visit g n ≤ visit (complete g) n := by
  rw [visit_eq,visit_eq]
  exact complete_credit 1 0 g n

theorem Grid.saturate (hg : Grid g) : Saturated (complete g) := by
  refine ⟨fun a n ha => (hg.positive a n ha).trans (completeAt_ge 1 0 g a n),fun a ha => ?_⟩
  rw [visit_eq]
  exact hg.law.saturate 0 a ha

/-- A single exactly normalized integer table covers the visits of any real flow. -/
theorem saturate_dom {e : EdgeMass} (he : Law 1 e) :
    ∃ g : Table, Saturated g ∧ ∀ n, 0 < n → (1/32) * income 1 e n ≤ visit g n :=
  ⟨complete (digitize e),(digitize_grid he he.close).saturate,
    fun n hn => (digitize_dom he.close n hn).trans (complete_visit _ _)⟩

/-- Even a prescribed finite part of an infinite legal table can be left untouched. -/
theorem Grid.saturate_after (hg : Grid g) (L : ℕ) :
    ∃ h : Table, Saturated h ∧ ∀ a n, n ≤ L → h a n = g a n := by
  refine ⟨completeAt 1 L g,⟨fun a n ha =>
    (hg.positive _ _ ha).trans (completeAt_ge 1 L g a n),fun a ha => ?_⟩,fun a n hn => ?_⟩
  · rw [visit_eq]
    exact hg.law.saturate L a ha
  · rw [completeAt_eq]
    simp [extra,not_lt_of_ge hn]

end PrimitiveGrowth.Flow

end
