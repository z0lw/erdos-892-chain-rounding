module

public import Erdos892.RefinedGrid
public import Erdos892.WalkTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational walks with uniform multiplicative accuracy and an explicit denominator bound
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

def Precision (S : ℕ) (P : EdgeMass) : Prop :=
  ∀ a n, Arc a n → ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ s ≤ S*n^2 ∧ P a n = (r:ℝ) / s

noncomputable def route (S : ℕ) (g : Table) : EdgeMass :=
  fun a n => line a (g a) n / income S (value g) a

variable {P : EdgeMass} {g : Table} {S : ℕ} {e : EdgeMass}

theorem precision_one (P : EdgeMass) : Precision 1 P ↔ Small P := by
  simp only [Precision,Small,one_mul]

theorem Precision.rational (hs : Precision S P) (h : Kernel P) : Rational P := by
  intro a n
  by_cases ha : Arc a n
  · obtain ⟨r,s,_,_,_,he⟩ := hs a n ha
    exact ⟨(r:ℚ) / s,by simpa only [Rat.cast_div,Rat.cast_natCast] using he⟩
  · exact ⟨0,by simp [h.support _ _ ha]⟩

theorem ExactGrid.kernel (hg : ExactGrid S g) : Kernel (route S g) := by
  refine ⟨fun a n => div_nonneg (line_nonneg _ _ _) (hg.law.nonneg _),fun a n hn => ?_,
    fun a ha => ?_⟩
  · simp [route,line,hn]
  have h := (hg.full a ha).div_const (income S (value g) a)
  rw [div_self (hg.strict ha).ne'] at h
  exact h

theorem ExactGrid.precision (hg : ExactGrid S g) : Precision S (route S g) := by
  rintro a _ ⟨ha,p,hp,rfl⟩
  have hu := hg.credit_le ha
  have hv := hg.credit_pos ha
  have harr : Arc a (a*p) := ⟨ha,p,hp,rfl⟩
  refine ⟨g a (a*p),credit S g a * p^2,hg.positive _ _ harr,
    Nat.mul_pos hv (pow_pos hp.pos _),?_,?_⟩
  · rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ hu
  · rw [route,line,ite_eq_left harr,credit_eq]
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hv' : 0 < (credit S g a:ℝ) := by exact_mod_cast hv
    push_cast
    field_simp

theorem ExactGrid.hits (hg : ExactGrid S g) (n : ℕ) :
    (S:ℝ) * Flow.hits (route S g) n = income S (value g) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hits_eq,income,income,mul_add,mul_sum]
    congr 1
    · split <;> simp
    refine sum_congr rfl fun a ha => ?_
    have har := mem_pred.mp ha
    rw [traffic,← mul_assoc,ih a har.lt,route,line,ite_eq_left har,
      mul_div_cancel₀ _ (hg.strict har.1).ne']
    rfl

/-- Accuracy K/(K+1) simultaneously at every vertex, using a denominator at most
(K+1)n² on each edge into n, including edges that were originally zero. -/
theorem rational_dom (he : Law 1 e) (K : ℕ) :
    ∃ P, Kernel P ∧ Precision (K+1) P ∧
      (∀ n, 0 < n → K * income 1 e n ≤ ((K:ℝ)+1)*hits P n) ∧
      ∀ n, 0 < n → ∃ c : ℕ, hits P n = (c:ℝ) / (((K:ℝ)+1) * (n:ℝ)^2) := by
  obtain ⟨g,hg,hd⟩ := refined_grid he K
  have heq (n : ℕ) := hg.hits n
  simp only [Nat.cast_add,Nat.cast_one] at heq
  refine ⟨_,hg.kernel,hg.precision,fun n hn => (hd _ hn).trans_eq (heq n).symm,fun n _ => ?_⟩
  refine ⟨credit (K+1) g n,?_⟩
  have h' := hg.hits n
  rw [credit_eq,Nat.cast_add,Nat.cast_one] at h'
  rw [mul_comm ((K:ℝ)+1) ((n:ℝ)^2),← div_div,eq_div_iff (by positivity),
    mul_comm _ ((K:ℝ)+1)]
  exact h'

/-- Some loss of order 1/S is inevitable with these denominator bounds. -/
theorem first_step_loss (h : Kernel P) (hs : Precision S P) :
    hits P 2 ≤ 1 - 1 / (9 * (S:ℝ)) := by
  have he : hits P 2 = P 1 2 := by
    rw [hits_primes P (by decide),Nat.prime_two.primeFactors,sum_singleton]
    simp [hits_one]
  have hr := h.unit 1 (by decide)
  have hrow := (hr.summable.sum_le_tsum {2,3} (fun n _ => h.nonneg 1 n)).trans_eq hr.tsum_eq
  rw [sum_insert (by decide),sum_singleton] at hrow
  obtain ⟨r,s,hr',hs',hu,hv⟩ := hs 1 3 ⟨by decide,3,by decide,rfl⟩
  have hh : 1 / (9*(S:ℝ)) ≤ P 1 3 := by
    rw [hv]
    have hl : (s:ℝ) ≤ 9 * S := by
      norm_num at hu
      rw [mul_comm]
      exact_mod_cast hu
    have hpos : (0:ℝ) < s := by exact_mod_cast hs'
    exact (one_div_le_one_div_of_le hpos hl).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ r from hr')) hpos.le)
  linarith

end PrimitiveGrowth.Flow

end
