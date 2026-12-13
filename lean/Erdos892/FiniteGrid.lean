module

public import Erdos892.WalkTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite integer certificates for prefix obstructions
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

/-- A genuine finite search space. Only entries on prime steps are read. -/
abbrev Code (N : ℕ) := Fin (N+1) → Fin (N+1) → Fin (N^2+1)

def read {N : ℕ} (c : Code N) (a n : ℕ) : ℕ :=
  if ha : a ≤ N then
    if hn : n ≤ N then (c ⟨a,Nat.lt_succ_of_le ha⟩ ⟨n,Nat.lt_succ_of_le hn⟩).val
    else 0
  else 0

def encode (N : ℕ) (g : Table) : Code N :=
  fun a n => ⟨min (g a.val n.val) (N^2),Nat.lt_succ_of_le (min_le_right ..)⟩

def Legal {N : ℕ} (c : Code N) : Prop :=
  (∀ a n, Arc a n → n ≤ N → 1 ≤ read c a n) ∧
  (∀ a ∈ Icc 1 N, out (value (read c)) a N ≤ visit (read c) a)

variable {X : ℕ → ℕ} {w : ℕ → ℝ} {g : Table} {a n l N : ℕ} {c : Code N}

theorem read_past (c : Code N) (hn : N < n) (a : ℕ) : read c a n = 0 := by
  simp [read,not_le.mpr hn]

theorem Legal.law (h : Legal c) : Law 1 (value (read c)) := by
  refine ⟨zero_le_one,fun a n _ => by unfold value; positivity,fun a ha M => ?_⟩
  rw [← visit_eq]
  have hb : out (value (read c)) a M ≤ out (value (read c)) a N := by
    have he : out (value (read c)) a M =
        ∑ n ∈ (succ a M).filter (fun n => n ≤ N), value (read c) a n := by
      rw [sum_filter,out]
      refine sum_congr rfl fun n _ => ?_
      split
      · rfl
      · next hn => simp [value,read_past c (lt_of_not_ge hn)]
    rw [he]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold value; positivity)
    intro n hn
    obtain ⟨hu,hl⟩ := mem_filter.mp hn
    exact mem_succ.mpr ⟨(mem_succ.mp hu).1,hl⟩
  refine hb.trans ?_
  by_cases hu : a ≤ N
  · exact h.2 a (mem_Icc.mpr ⟨ha,hu⟩)
  have he : succ a N = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
    obtain ⟨har,hl⟩ := mem_succ.mp hn
    exact hu (har.lt.le.trans hl)
  rw [out,he,sum_empty]
  exact visit_pos _ _

theorem Grid.read_encode (hg : Grid g) (ha : Arc a n) (hn : n ≤ N) :
    read (encode N g) a n = g a n := by
  have ha' := ha.lt.le.trans hn
  have hu := (hg.entry_le ha).trans (Nat.pow_le_pow_left hn 2)
  simp [read,encode,ha',hn,min_eq_left hu]

theorem Grid.visit_encode (hg : Grid g) (hn : n ≤ N) :
    visit (read (encode N g)) n = visit g n := by
  rw [visit_eq,visit_eq,income,income]
  refine congrArg (_ + ·) (sum_congr rfl fun a ha => ?_)
  rw [value,value,hg.read_encode (mem_pred.mp ha) hn]

theorem Grid.legal (hg : Grid g) (N : ℕ) : Legal (encode N g) := by
  refine ⟨fun a n ha hn => ?_,fun a ha => ?_⟩
  · rw [hg.read_encode ha hn]
    exact hg.positive _ _ ha
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  rw [hg.visit_encode hu]
  refine le_trans (le_of_eq ?_) (hg.row a hl N)
  refine sum_congr rfl (fun n hn => ?_)
  obtain ⟨har,hb⟩ := mem_succ.mp hn
  rw [value,value,hg.read_encode har hb]

theorem Grid.low_encode (hg : Grid g) (hp : 0 < n) (hn : n ≤ N) :
    low (visit (read (encode N g))) n = low (visit g) n := by
  apply le_antisymm
  · exact le_low hp fun a ha => (low_le _ (mem_Icc.mp ha).1 (mem_Icc.mp ha).2).trans_eq
      (hg.visit_encode ((mem_Icc.mp ha).2.trans hn))
  · exact le_low hp fun a ha => (low_le _ (mem_Icc.mp ha).1 (mem_Icc.mp ha).2).trans_eq
      (hg.visit_encode ((mem_Icc.mp ha).2.trans hn)).symm

theorem Grid.score_encode (hg : Grid g) (hm : Monotone X) (hp : ∀ i, 0 < X i)
    (w : ℕ → ℝ) (l : ℕ) :
    score X w (visit (read (encode (X l) g))) l = score X w (visit g) l := by
  refine sum_congr rfl (fun i hi => ?_)
  rw [hg.low_encode (hp i) (hm (Nat.le_of_lt_succ (mem_range.mp hi)))]

/-- Failure of the finite t-test is witnessed by a short list of integers. -/
def Bound (X : ℕ → ℕ) (w : ℕ → ℝ) (l : ℕ) (C : ℝ) : Prop :=
  ∀ c : Code (X l), Legal c → score X w (visit (read c)) l ≤ C

variable {t C : ℝ}

theorem Realizes.bound (hm : Monotone X) (hp : ∀ i, 0 < X i) (ht : 0 < t)
    (h : Realizes X w l t) : Bound X w l (1/t) := by
  obtain ⟨f,z,hf,hq⟩ := h
  intro c hc
  rw [show visit (read c) = income 1 (value (read c)) from funext (visit_eq _)]
  exact (le_div_iff₀' ht).mpr (hc.law.weak hm hp hf hq)

theorem Bound.unit (h : Bound X w l C) (hm : Monotone X) (hp : ∀ i, 0 < X i)
    (hw : ∀ i, 0 ≤ w i) {e : EdgeMass} (he : Law 1 e) :
    score X w (income 1 e) l ≤ 32 * C := by
  have hg := digitize_grid he he.close
  have hs := h _ (hg.legal (X l))
  rw [hg.score_encode hm hp] at hs
  have hd := score_dom hp hw (by norm_num : (0:ℝ) ≤ 1/32) (digitize_dom he.close) l
  linarith

theorem Bound.realize (h : Bound X w l C) (hm : Monotone X) (hp : ∀ i, 0 < X i)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 < C) :
    Realizes X w l (32*C)⁻¹ := by
  refine (finite_iff hm hp hw (by positivity)).mpr fun R e he => ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases eq_or_lt_of_le he.root with hr|hr
  · subst R
    rw [mul_zero]
    exact he.zero_score hp hw l
  obtain ⟨hu,hd⟩ := he.normalize hr
  exact (inv_mul_le_iff₀' hr).mp ((score_dom hp hw (inv_nonneg.mpr hr.le)
    (fun n _ => (hd n).le) l).trans (h.unit hm hp hw hu))

theorem bound_iff (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    Valid X w ↔ ∃ C : ℝ, 0 < C ∧ ∀ l, Bound X w l C := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨1/t,by positivity,fun l => (h l).bound hm hp ht⟩
  · rintro ⟨C,hc,h⟩
    exact ⟨(32*C)⁻¹,by positivity,fun l => (h l).realize hm hp hw hc⟩

/-- The search for a finite strict violation halts at every threshold on an invalid input. -/
theorem certificates (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    ¬ Valid X w ↔ ∀ C : ℝ, 0 < C → ∃ l, ∃ c : Code (X l), Legal c ∧
      C < score X w (visit (read c)) l := by
  rw [bound_iff hm hp hw]
  simp only [Bound,not_exists,not_and,not_forall,not_le]
  simp only [exists_prop]

end PrimitiveGrowth.Flow

end
