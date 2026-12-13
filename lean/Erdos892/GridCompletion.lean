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

theorem visit_mono (hh : ∀ a n, Arc a n → g a n ≤ h a n) (n : ℕ) :
    visit g n ≤ visit h n := by
  rw [visit_eq,visit_eq,income,income]
  refine add_le_add le_rfl (sum_le_sum fun u hu => ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh u n (mem_pred.mp hu))) (sq_nonneg _)

theorem visit_congr (hh : ∀ u, u < a → g u a = h u a) : visit g a = visit h a := by
  rw [visit_eq,visit_eq,income,income]
  exact congrArg (_ + ·) (sum_congr rfl (fun u hu => by
    rw [value,value,hh _ (mem_pred.mp hu).lt]))

/-- Processing rows in increasing order ensures that every extra chip received in
a later row will also be spent in full. -/
noncomputable def complete (g : Table) (a : ℕ) : ℕ → ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ → ℕ) a fun a f =>
    let h := fun u => if hu : u < a then f u hu else fun _ => 0
    fun n => g a n + extra a (visit h a - total g a) n

theorem complete_eq (g : Table) (a : ℕ) :
    complete g a = fun n => g a n + extra a (visit (complete g) a - total g a) n := by
  let h := fun u => if u < a then complete g u else fun _ => 0
  have hh : visit h a = visit (complete g) a :=
    visit_congr (fun u hu => by simp [h,hu])
  rw [← hh]
  unfold complete
  rw [Nat.strongRecOn_eq]
  rfl

theorem complete_ge (g : Table) (a n : ℕ) : g a n ≤ complete g a n := by
  rw [complete_eq]
  exact Nat.le_add_right _ _

theorem complete_visit (g : Table) (n : ℕ) : visit g n ≤ visit (complete g) n :=
  visit_mono (fun a n _ => complete_ge _ a n) n

theorem Grid.saturate (hg : Grid g) : Saturated (complete g) := by
  refine ⟨fun a n ha => (hg.positive a n ha).trans (complete_ge g a n),fun a ha => ?_⟩
  have hle := (hg.total_le ha).trans (complete_visit g a)
  have hs := (hg.has_total ha).add (spend_extra ha (sub_nonneg.mpr hle))
  rw [add_sub_cancel] at hs
  rw [complete_eq g a,line_add]
  exact hs

/-- A single exactly normalized integer table covers the visits of any real flow. -/
theorem saturate_dom {e : EdgeMass} (he : Law 1 e) :
    ∃ g : Table, Saturated g ∧ ∀ n, 0 < n → (1/32) * income 1 e n ≤ visit g n :=
  ⟨complete (digitize e),(digitize_grid he he.close).saturate,
    fun n hn => (digitize_dom he.close n hn).trans (complete_visit _ _)⟩

end PrimitiveGrowth.Flow

end
