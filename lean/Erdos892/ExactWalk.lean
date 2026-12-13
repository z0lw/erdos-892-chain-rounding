module

public import Erdos892.RefinedWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact prefix feasibility tested by rational prime walks
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

variable {X : ℕ → ℕ} {w : ℕ → ℝ} {l : ℕ} {t : ℝ}

theorem unit_iff (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) :
    Realizes X w l t ↔ ∀ e, Law 1 e → t * score X w (income 1 e) l ≤ 1 := by
  rw [finite_iff hm hp hw ht]
  constructor
  · exact fun h => h 1
  intro h R e he
  rcases eq_or_lt_of_le he.root with hr|hr
  · subst R
    exact mul_nonpos_of_nonneg_of_nonpos ht (he.zero_score hp hw l)
  obtain ⟨hu,hd⟩ := he.normalize hr
  have hs := score_dom hp hw (inv_nonneg.mpr hr.le) (fun n _ => (hd n).le) l
  have hh := (mul_le_mul_of_nonneg_left hs ht).trans (h _ hu)
  rw [mul_left_comm,inv_mul_le_iff₀ hr,mul_one] at hh
  exact hh

/-- A single approximation factor holds at all scales. -/
theorem accurate {e : EdgeMass} (he : Law 1 e) (K : ℕ) :
    ∃ P, Kernel P ∧ Precision (K+1) P ∧
      ∀ n, 0 < n → (K / ((K:ℝ)+1)) * income 1 e n ≤ hits P n := by
  obtain ⟨P,hp,hs,hd,_⟩ := rational_dom he K
  refine ⟨P,hp,hs,fun n hn => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
  exact hd _ hn

theorem all_precision (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (h : ∀ S P, Kernel P → Precision (S+1) P → t * score X w (hits P) l ≤ 1)
    {e : EdgeMass} (he : Law 1 e) :
    t * score X w (income 1 e) l ≤ 1 := by
  by_contra! hbig
  have hd := sub_pos.mpr hbig
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / (t * score X w (income 1 e) l - 1))
  rw [div_lt_iff₀ hd] at hK
  obtain ⟨P,hp',hs,hdom⟩ := accurate he K
  have hb := (mul_le_mul_of_nonneg_left (score_dom hp hw (by positivity) hdom l) ht).trans
    (h K P hp' hs)
  rw [mul_left_comm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hb
  linarith

/-- The exact threshold can be tested on strictly positive rational kernels.
There need not be equality for any one of these kernels. -/
theorem precision_iff (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) :
    Realizes X w l t ↔
      ∀ S P, Kernel P → Precision (S+1) P → t * score X w (hits P) l ≤ 1 := by
  rw [unit_iff hm hp hw ht]
  constructor
  · intro h _ P hP _
    rw [show hits P = income 1 (traffic P) from funext (hits_eq P)]
    exact h _ hP.law
  · exact fun h _ he => all_precision hp hw ht h he

/-- The unqualified rational-walk statement also follows. -/
theorem rational_iff (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) :
    Realizes X w l t ↔ ∀ P, Kernel P → Rational P → t * score X w (hits P) l ≤ 1 := by
  constructor
  · intro h P hP _
    rw [show hits P = income 1 (traffic P) from funext (hits_eq P)]
    exact (unit_iff hm hp hw ht).mp h _ hP.law
  · intro h
    exact (precision_iff hm hp hw ht).mpr fun _ P hP hs => h _ hP (hs.rational hP)

end PrimitiveGrowth.Flow

end
