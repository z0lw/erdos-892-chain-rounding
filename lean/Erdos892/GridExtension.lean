module

public import Erdos892.FiniteGrid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which finite integer tables have an infinite positive extension?
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

open scoped Classical

def ones : Table := fun _ _ => 1

/-- A single universal constant controls extension of every finite table. -/
noncomputable def sigma : ℝ := ∑' p : ℕ, if p.Prime then (1:ℝ)/(p:ℝ)^2 else 0

variable {a n N : ℕ} {c : Code N} {g : Table}

theorem ones_grid : Grid ones := by
  have hz : Law 1 0 := by
    refine ⟨zero_le_one,fun _ _ _ => le_rfl,fun a _ _ => ?_⟩
    simp only [out,income,Pi.zero_apply,sum_const_zero,add_zero]
    split <;> norm_num
  have he : digitize 0 = ones := by
    funext a n
    norm_num [digitize,ones]
  rw [← he]
  exact digitize_grid hz hz.close

theorem prime_sum : HasSum (fun p : ℕ => if p.Prime then (1:ℝ)/(p:ℝ)^2 else 0) sigma := by
  have h := ones_grid.law.has_total (a := 1) (by decide)
  have he : line 1 (ones 1) = fun p : ℕ => if p.Prime then (1:ℝ)/(p:ℝ)^2 else 0 := by
    funext p
    simp [line,ones,Arc]
  unfold total at h
  rw [he] at h
  exact h

theorem sigma_le : sigma ≤ 35/72 := by
  refine Real.tsum_le_of_sum_range_le (fun p => by split <;> positivity) fun M => ?_
  rw [← sum_filter]
  refine le_trans ?_ (candidates_bound M)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  exact mem_candidates (mem_filter.mp hp).2 (mem_range.mp (mem_filter.mp hp).1).le

theorem constant_row (ha : 0 < a) : HasSum (line a (ones a)) (sigma/(a:ℝ)^2) := by
  have hi : Function.Injective (fun p => a*p) := fun _ _ he => Nat.mul_left_cancel ha he
  refine (hi.hasSum_iff (f := line a (ones a)) ?_).mp ?_
  · intro n hn
    have h : ¬Arc a n := by
      rintro ⟨_,p,_,he⟩
      exact hn ⟨p,he⟩
    simp [line,h]
  · refine (prime_sum.div_const ((a:ℝ)^2)).congr_fun (fun p => ?_)
    have hp : Arc a (a*p) ↔ p.Prime := by
      constructor
      · rintro ⟨_,q,hq,he⟩
        exact (Nat.mul_left_cancel ha he) ▸ hq
      · exact fun h => ⟨ha,p,h,rfl⟩
    simp only [Function.comp_apply,line,hp,ones,Nat.cast_one,Nat.cast_mul,mul_pow]
    split
    · ring
    · simp

def pad (c : Code N) : Table := fun a n => if n ≤ N then read c a n else 1

def Extends (c : Code N) (g : Table) : Prop :=
  ∀ a n, Arc a n → n ≤ N → g a n = read c a n

def Extendible (c : Code N) : Prop := ∃ g, Saturated g ∧ Extends c g

theorem pad_extends (c : Code N) : Extends c (pad c) :=
  fun a n _ hn => by simp [pad,hn]

theorem Extends.visit (h : Extends c g) (hn : n ≤ N) : Flow.visit g n = Flow.visit (read c) n := by
  rw [visit_eq,visit_eq,income,income]
  refine congrArg (_ + ·) (sum_congr rfl (fun a ha => ?_))
  rw [value,value,h a n (mem_pred.mp ha) hn]

theorem pad_later (c : Code N) (hn : N < n) : visit (pad c) n = visit ones n := by
  rw [visit_eq,visit_eq,income,income]
  refine congrArg (_ + ·) (sum_congr rfl (fun a _ => ?_))
  simp [value,pad,ones,not_le.mpr hn]

theorem pad_row_later (c : Code N) (ha : 0 < a) (hl : N < a) (M : ℕ) :
    out (value (pad c)) a M ≤ visit (pad c) a := by
  rw [pad_later _ hl]
  refine le_trans ?_ (ones_grid.row _ ha M)
  refine sum_le_sum fun n hn => ?_
  have hl' : ¬n ≤ N := not_le.mpr (hl.trans (mem_succ.mp hn).1.lt)
  simp [value,pad,hl',ones]

theorem Legal.pad_pos (h : Legal c) (ha : Arc a n) : 1 ≤ pad c a n := by
  unfold pad
  split
  · next hn => exact h.1 _ _ ha hn
  · exact le_rfl

theorem pad_iff (c : Code N) : Extendible c ↔ Grid (pad c) := by
  constructor
  · rintro ⟨g,hg,he⟩
    have hb (a n : ℕ) (ha : Arc a n) : pad c a n ≤ g a n := by
      by_cases hn : n ≤ N
      · rw [he a n ha hn,pad_extends c a n ha hn]
      · simpa [pad,hn] using hg.positive _ _ ha
    refine ⟨fun a n ha => ?_,fun a ha M => ?_⟩
    · by_cases hn : n ≤ N
      · rw [pad_extends c a n ha hn,← he _ _ ha hn]
        exact hg.positive _ _ ha
      · simp [pad,hn]
    by_cases hl : a ≤ N
    · rw [(pad_extends c).visit hl,← he.visit hl]
      refine le_trans ?_ (hg.grid.row _ ha M)
      exact sum_le_sum fun n hn => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hb _ _ (mem_succ.mp hn).1)) (sq_nonneg _)
    exact pad_row_later c ha (lt_of_not_ge hl) M
  · intro h
    obtain ⟨g,hg,he⟩ := h.saturate_after N
    exact ⟨g,hg,fun a n ha hn => (he a n hn).trans (pad_extends c _ _ ha hn)⟩

noncomputable def charge (c : Code N) (a : ℕ) : ℝ :=
  sigma / (a:ℝ)^2 + ∑ n ∈ succ a N, ((read c a n : ℝ)-1) / (n:ℝ)^2

theorem charge_sum (c : Code N) (ha : 0 < a) :
    HasSum (line a (pad c a)) (charge c a) := by
  let d := fun n => line a (pad c a) n - line a (ones a) n
  have hd : HasSum d (∑ n ∈ succ a N, d n) := by
    refine hasSum_sum_of_ne_finset_zero (fun n hn => ?_)
    by_cases he : Arc a n
    · have hu : ¬n ≤ N := fun h => hn (mem_succ.mpr ⟨he,h⟩)
      simp [d,line,pad,ones,hu]
    · simp [d,line,he]
  have hh : charge c a = sigma/(a:ℝ)^2 + ∑ n ∈ succ a N, d n := by
    refine congrArg (_ + ·) (sum_congr rfl (fun n hn => ?_))
    obtain ⟨he,hl⟩ := mem_succ.mp hn
    simp [d,line,pad,ones,he,hl,sub_div]
  rw [hh]
  exact ((constant_row ha).add hd).congr_fun (fun n => by unfold d; ring)

/-- A finite table extends to a full positive table if and only if it can pay
the baseline for the entire unassigned tail in every fixed row. -/
theorem extension_iff (h : Legal c) :
    Extendible c ↔ ∀ a ∈ Icc 1 N, charge c a ≤ visit (read c) a := by
  rw [pad_iff]
  constructor
  · intro hg a ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp ha
    have he := (charge_sum c hl).tsum_eq
    rw [← he,← (pad_extends c).visit hu,visit_eq _ a]
    exact hg.law.total_le hl
  · intro hb
    refine ⟨fun _ _ he => h.pad_pos he,fun a ha M => ?_⟩
    have hs := charge_sum c ha
    have hh := (hs.summable.sum_le_tsum (succ a M)
      (fun n _ => line_nonneg _ _ n)).trans_eq hs.tsum_eq
    have step : out (value (pad c)) a M ≤ charge c a := by
      refine le_trans ?_ hh
      exact sum_le_sum fun n hn => le_of_eq (by
        rw [line,ite_eq_left (mem_succ.mp hn).1]; rfl)
    by_cases hu : a ≤ N
    · rw [(pad_extends c).visit hu]
      exact step.trans (hb _ (mem_Icc.mpr ⟨ha,hu⟩))
    exact pad_row_later c ha (lt_of_not_ge hu) M

end PrimitiveGrowth.Flow

end
