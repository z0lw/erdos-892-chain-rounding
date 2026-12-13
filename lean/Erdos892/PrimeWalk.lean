module

public import Erdos892.GridCompletion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transition tables on prime multiples and their hitting recursion
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

/-- The second coordinate of P is the target n = a*p. Non-edges are zero. -/
structure Kernel (P : EdgeMass) : Prop where
  nonneg : ∀ a n, 0 ≤ P a n
  support : ∀ a n, ¬ Arc a n → P a n = 0
  unit : ∀ a, 0 < a → HasSum (P a) 1

/-- Hit probabilities, defined without path space. -/
noncomputable def hits (P : EdgeMass) (n : ℕ) : ℝ :=
  Nat.strongRecOn (motive := fun _ => ℝ) n fun n f =>
    (if n = 1 then 1 else 0) + ∑ a ∈ pred n, (if h : a < n then f a h else 0) * P a n

noncomputable def traffic (P : EdgeMass) : EdgeMass := fun a n => hits P a * P a n

theorem hits_eq (P : EdgeMass) (n : ℕ) : hits P n = income 1 (traffic P) n := by
  rw [hits,Nat.strongRecOn_eq]
  rw [income]
  refine congrArg (_ + ·) (sum_congr rfl fun a ha => ?_)
  rw [dite_eq_left (mem_pred.mp ha).lt]
  rfl

theorem hits_one (P : EdgeMass) : hits P 1 = 1 := by rw [hits_eq,income_one]

theorem hits_gt (P : EdgeMass) {n : ℕ} (hn : 1 < n) :
    hits P n = ∑ a ∈ pred n, hits P a * P a n := by
  rw [hits_eq,income_gt _ _ hn]; rfl

variable {P : EdgeMass} {a p n : ℕ} {g : Table}

theorem Kernel.hits_nonneg (h : Kernel P) (n : ℕ) : 0 ≤ hits P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hits_eq,income]
    refine add_nonneg ?_ (sum_nonneg fun a ha =>
      mul_nonneg (ih a (mem_pred.mp ha).lt) (h.nonneg _ _))
    split <;> norm_num

theorem Kernel.law (h : Kernel P) : Law 1 (traffic P) := by
  refine ⟨zero_le_one,fun a n _ => mul_nonneg (h.hits_nonneg _) (h.nonneg _ _),fun a ha N => ?_⟩
  rw [← hits_eq,out]
  simp only [traffic,← mul_sum]
  have hr := h.unit a ha
  exact mul_le_of_le_one_right (h.hits_nonneg _)
    ((hr.summable.sum_le_tsum _ (fun n _ => h.nonneg _ n)).trans_eq hr.tsum_eq)

theorem Kernel.prime_row (h : Kernel P) (ha : 0 < a) :
    HasSum (fun p => P a (a*p)) 1 := by
  have hi : Function.Injective (fun p => a*p) := fun _ _ he => Nat.mul_left_cancel ha he
  refine (hi.hasSum_iff (f := P a) ?_).mpr (h.unit _ ha)
  rintro n hn
  refine h.support _ _ (fun he => hn ?_)
  obtain ⟨_,p,_,he⟩ := he
  exact ⟨p,he⟩

theorem Kernel.off_prime (h : Kernel P) (hp : ¬p.Prime) : P a (a*p) = 0 := by
  refine h.support _ _ ?_
  rintro ⟨ha,q,hq,he⟩
  exact hp ((Nat.mul_left_cancel ha he) ▸ hq)

/-- Every positive entry is represented with a positive denominator at most n².
Requiring positivity at every arc is part of the restriction. -/
def Small (P : EdgeMass) : Prop :=
  ∀ a n, Arc a n → ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ s ≤ n^2 ∧ P a n = (r:ℝ) / s

def Rational (P : EdgeMass) : Prop := ∀ a n, ∃ q : ℚ, P a n = (q:ℝ)

theorem Small.rational (hs : Small P) (h : Kernel P) : Rational P := by
  intro a n
  by_cases ha : Arc a n
  · obtain ⟨r,s,_,_,_,he⟩ := hs a n ha
    exact ⟨(r:ℚ) / s,by simpa only [Rat.cast_div,Rat.cast_natCast] using he⟩
  · exact ⟨0,by simp [h.support _ _ ha]⟩

noncomputable def transition (g : Table) : EdgeMass :=
  fun a n => line a (g a) n / visit g a

theorem Grid.visit_strict (hg : Grid g) (ha : 0 < a) : 0 < visit g a := by
  have := hg.chips_pos ha
  unfold visit
  positivity

theorem Saturated.kernel (hs : Saturated g) : Kernel (transition g) := by
  refine ⟨fun a n => div_nonneg (line_nonneg _ _ _) (visit_pos _ _),fun a n hn => ?_,
    fun a ha => ?_⟩
  · simp [transition,line,hn]
  have h := (hs.full a ha).div_const (visit g a)
  rw [div_self (hs.grid.visit_strict ha).ne'] at h
  exact h

theorem Grid.small (hg : Grid g) : Small (transition g) := by
  rintro a n (har : Arc a n)
  obtain ⟨ha,p,hp,rfl⟩ := har
  have hu := hg.chips_le ha
  have hv := hg.chips_pos ha
  have harr : Arc a (a*p) := ⟨ha,p,hp,rfl⟩
  refine ⟨g a (a*p),chips g a * p^2,hg.positive _ _ harr,
    Nat.mul_pos hv (pow_pos hp.pos _),?_,?_⟩
  · rw [mul_pow]
    exact Nat.mul_le_mul_right _ hu
  · rw [transition,line,ite_eq_left harr,visit]
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hv' : 0 < (chips g a:ℝ) := by exact_mod_cast hv
    push_cast
    field_simp

theorem Grid.hits (hg : Grid g) (n : ℕ) :
    Flow.hits (transition g) n = visit g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hits_eq,visit_eq,income,income]
    refine congrArg (_ + ·) (sum_congr rfl fun a ha => ?_)
    have har := mem_pred.mp ha
    rw [traffic,ih a har.lt,transition,line,ite_eq_left har,mul_div_cancel₀ _ (hg.visit_strict har.1).ne']
    rfl

end PrimitiveGrowth.Flow

end
