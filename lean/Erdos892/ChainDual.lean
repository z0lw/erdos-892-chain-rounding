module

public import Erdos892.PrefixPrices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The dual of the chain constraints in prime-edge coordinates
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

open scoped Classical

/-- Prices of nonnegativity, ceilings, proper prime steps, the initial
step, and prefix quotas. Only finitely many coordinates enter any test. -/
structure Dual where
  u : ℕ → ℝ
  d : ℕ → ℝ
  e : EdgeMass
  R : ℝ
  y : ℕ → ℝ

namespace Dual

def Good (b : Dual) : Prop :=
  (∀ n, 0 ≤ b.u n) ∧ (∀ n, 0 ≤ b.d n) ∧ (∀ a n, 0 ≤ b.e a n) ∧
  0 ≤ b.R ∧ ∀ n, 0 ≤ b.y n

noncomputable def mix (r : ℝ) (b : Dual) (s : ℝ) (c : Dual) : Dual :=
  ⟨fun n => r * b.u n + s * c.u n, fun n => r * b.d n + s * c.d n,
   fun a n => r * b.e a n + s * c.e a n, r * b.R + s * c.R,
   fun i => r * b.y i + s * c.y i⟩

abbrev Var := ℕ ⊕ ℕ

def vars (N : ℕ) := (Icc 1 N).disjSum (Icc 1 N)

noncomputable def coeff (X : ℕ → ℕ) (l : ℕ) (b : Dual) : Var → ℝ
  | .inl n => income b.R b.e n - b.u n - bill X l b.y n
  | .inr n => b.d n + out b.e n (X l) - income b.R b.e n

noncomputable def cost (X : ℕ → ℕ) (w : ℕ → ℝ) (l : ℕ) (t : ℝ) (b : Dual) :=
  ∑ n ∈ Icc 1 (X l), b.d n - t * amount w l b.y

variable (X : ℕ → ℕ) (w : ℕ → ℝ) (l : ℕ) (t r : ℝ) (b : Dual) (s : ℝ) (c : Dual)

theorem mix_income (n : ℕ) :
    income (mix r b s c).R (mix r b s c).e n =
      r * income b.R b.e n + s * income c.R c.e n := by
  simp only [income,mix,sum_add_distrib,← mul_sum]
  split <;> ring

theorem mix_coeff (v : Var) :
    coeff X l (mix r b s c) v = r * coeff X l b v + s * coeff X l c v := by
  cases v <;> simp only [coeff,mix_income]
  · simp only [bill,mix,sum_add_distrib,← mul_sum]
    ring
  · simp only [out,mix,sum_add_distrib,← mul_sum]
    ring

theorem mix_cost :
    cost X w l t (mix r b s c) = r * cost X w l t b + s * cost X w l t c := by
  simp only [cost,amount,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

noncomputable def prices : Prices Dual Var :=
  ⟨mix,coeff X l,cost X w l t,mix_coeff X l,mix_cost X w l t⟩

theorem good_cone : (prices X w l t).Cone Good := by
  intro r b s c hr hb hs hc
  have add {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
      0 ≤ r*a+s*d := add_nonneg (mul_nonneg hr ha) (mul_nonneg hs hd)
  exact ⟨fun n => add (hb.1 n) (hc.1 n),fun n => add (hb.2.1 n) (hc.2.1 n),
    fun a n => add (hb.2.2.1 a n) (hc.2.2.1 a n), add hb.2.2.2.1 hc.2.2.2.1,
    fun i => add (hb.2.2.2.2 i) (hc.2.2.2.2 i)⟩

def Balanced (X : ℕ → ℕ) (l : ℕ) (b : Dual) : Prop :=
  ∀ v ∈ vars (X l), coeff X l b v = 0

theorem balance {X : ℕ → ℕ} {l n : ℕ} {b : Dual}
    (h : Balanced X l b) (hn : n ∈ Icc 1 (X l)) :
    b.d n = income b.R b.e n - out b.e n (X l) := by
  have hz := h (.inr n) (mem_disjSum.mpr (Or.inr ⟨n,hn,rfl⟩))
  rw [coeff] at hz
  linarith

theorem demand {X : ℕ → ℕ} {l n : ℕ} {b : Dual}
    (hb : Good b) (h : Balanced X l b) (hn : n ∈ Icc 1 (X l)) :
    bill X l b.y n ≤ income b.R b.e n := by
  have hz := h (.inl n) (mem_disjSum.mpr (Or.inl ⟨n,hn,rfl⟩))
  rw [coeff] at hz
  linarith [hb.1 n]

theorem source {X : ℕ → ℕ} {l : ℕ} {b : Dual}
    (h : Balanced X l b) (hp : 0 < X l) :
    ∑ n ∈ Icc 1 (X l), b.d n = b.R :=
  (sum_congr rfl fun _ hn => balance h hn).trans (net hp b.R b.e)

/-- Erase every edge arriving beyond the finite interval. -/
noncomputable def cut (N : ℕ) (b : Dual) : EdgeMass :=
  fun a n => if n ≤ N then b.e a n else 0

theorem cut_income {N n : ℕ} (h : n ≤ N) :
    income b.R (cut N b) n = income b.R b.e n := by
  simp [income,cut,h]

theorem cut_law {X : ℕ → ℕ} {l : ℕ} {b : Dual} (hb : Good b)
    (h : Balanced X l b) : Law b.R (cut (X l) b) := by
  refine ⟨hb.2.2.2.1,fun a n _ => ?_,fun a ha N => ?_⟩
  · unfold cut
    split
    · exact hb.2.2.1 _ _
    · exact le_rfl
  have bound : out (cut (X l) b) a N ≤ out b.e a (X l) := by
    unfold out cut
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hb.2.2.1 _ _)
    intro n hn
    obtain ⟨he,hl⟩ := mem_filter.mp hn
    exact mem_succ.mpr ⟨(mem_succ.mp he).1,hl⟩
  by_cases hu : a ≤ X l
  · rw [cut_income _ hu]
    exact bound.trans (sub_nonneg.mp ((balance h (mem_Icc.mpr ⟨ha,hu⟩)) ▸ hb.2.1 a))
  · have he : succ a (X l) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
      obtain ⟨har,hl⟩ := mem_succ.mp hn
      exact hu (har.lt.le.trans hl)
    refine bound.trans ?_
    rw [out,he,sum_empty,income]
    have hn : 0 ≤ if a = 1 then b.R else 0 := by
      split
      · exact hb.2.2.2.1
      · exact le_rfl
    refine add_nonneg hn (sum_nonneg (fun n _ => ?_))
    unfold cut
    split
    · exact hb.2.2.1 _ _
    · exact le_rfl

/-- Every balanced certificate is covered by the flow extracted from it. -/
theorem cover {X : ℕ → ℕ} {w : ℕ → ℝ} {l : ℕ} {b : Dual}
    (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i)
    (hb : Good b) (h : Balanced X l b) :
    amount w l b.y ≤ score X w (income b.R (cut (X l) b)) l := by
  refine bill_le_score hm hp hw (fun i _ => hb.2.2.2.2 i) (fun n hn => ?_)
  rw [cut_income b (mem_Icc.mp hn).2]
  exact demand hb h hn

end Dual

end PrimitiveGrowth.Flow

end
