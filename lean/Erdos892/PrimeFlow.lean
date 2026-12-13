module

public import Erdos892.Elimination
public import Erdos892.LinearSolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-step flows and a bound on mass crossing a finite interval
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

open scoped Classical

abbrev EdgeMass := ℕ → ℕ → ℝ

def Arc (a n : ℕ) : Prop :=
  0 < a ∧ ∃ p : ℕ, p.Prime ∧ a*p = n

variable {a n N M : ℕ}

theorem Arc.lt (h : Arc a n) : a < n := by
  obtain ⟨ha,p,hp,rfl⟩ := h
  simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt ha

theorem Arc.pos (h : Arc a n) : 0 < n := h.1.trans h.lt

theorem Arc.dvd (h : Arc a n) : a ∣ n := by
  obtain ⟨_,p,_,rfl⟩ := h
  exact dvd_mul_right _ _

noncomputable def pred (n : ℕ) := (Icc 1 n).filter (fun a => Arc a n)
noncomputable def succ (a N : ℕ) := (Icc 1 N).filter (Arc a)

theorem mem_pred : a ∈ pred n ↔ Arc a n := by
  rw [pred,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_Icc.mpr ⟨h.1,h.lt.le⟩,h⟩⟩

theorem mem_succ : n ∈ succ a N ↔ Arc a n ∧ n ≤ N := by
  rw [succ,mem_filter]
  exact ⟨fun h => ⟨h.2,(mem_Icc.mp h.1).2⟩,fun h => ⟨mem_Icc.mpr ⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem pred_one : pred 1 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
  obtain h := mem_pred.mp ha
  exact (not_lt_of_ge h.1) h.lt

theorem pred_exists (hn : 1 < n) : (pred n).Nonempty := by
  obtain ⟨p,hp,a,he⟩ := Nat.exists_prime_and_dvd hn.ne'
  have ha : 0 < a := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at he
    omega
  exact ⟨a,mem_pred.mpr ⟨ha,p,hp,(mul_comm a p).trans he.symm⟩⟩

noncomputable def income (R : ℝ) (e : EdgeMass) (n : ℕ) : ℝ :=
  (if n = 1 then R else 0) + ∑ a ∈ pred n, e a n

noncomputable def out (e : EdgeMass) (a N : ℕ) : ℝ := ∑ n ∈ succ a N, e a n

theorem income_one (R : ℝ) (e : EdgeMass) : income R e 1 = R := by
  simp [income,pred_one]

theorem income_gt (R : ℝ) (e : EdgeMass) (hn : 1 < n) :
    income R e n = ∑ a ∈ pred n, e a n := by
  simp [income,hn.ne']

/-- Flow can stop. Its source and every finite part of a row are controlled. -/
structure Law (R : ℝ) (e : EdgeMass) : Prop where
  root : 0 ≤ R
  pos : ∀ a n, Arc a n → 0 ≤ e a n
  spend : ∀ a, 0 < a → ∀ N, out e a N ≤ income R e a

variable {R : ℝ} {e : EdgeMass}

theorem Law.nonneg (h : Law R e) (n : ℕ) : 0 ≤ income R e n := by
  unfold income
  refine add_nonneg ?_ (sum_nonneg fun a ha => h.pos _ _ (mem_pred.mp ha))
  split
  · exact h.root
  · exact le_rfl

theorem sum_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ a ∈ pred n, F a n =
      ∑ a ∈ Icc 1 N, ∑ n ∈ succ a N, F a n := by
  have hp (n : ℕ) (hn : n ∈ Icc 1 N) :
      pred n = (Icc 1 N).filter (fun a => Arc a n) := by
    ext a
    rw [mem_pred,mem_filter]
    exact ⟨fun h => ⟨mem_Icc.mpr ⟨h.1,h.lt.le.trans (mem_Icc.mp hn).2⟩,h⟩,And.right⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ a ∈ Icc 1 N, if Arc a n then F a n else 0 := by
        refine sum_congr rfl fun n hn => ?_
        rw [hp n hn,sum_filter]
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => (sum_filter (Arc a) (F a)).symm

theorem total_income (hN : 0 < N) (R : ℝ) (e : EdgeMass) :
    ∑ n ∈ Icc 1 N, income R e n = R + ∑ a ∈ Icc 1 N, out e a N := by
  unfold income out
  rw [sum_add_distrib,sum_swap N e]
  simp [hN.ne']

theorem net (hN : 0 < N) (R : ℝ) (e : EdgeMass) :
    ∑ n ∈ Icc 1 N, (income R e n - out e n N) = R := by
  rw [sum_sub_distrib,total_income hN]
  ring

theorem Law.le_root (h : Law R e) (hn : 0 < n) : income R e n ≤ R := by
  have he : succ n n = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
    obtain ⟨ha,hu⟩ := mem_succ.mp ha
    exact ha.lt.not_ge hu
  have hle := single_le_sum
    (f := fun m => income R e m - out e m n)
    (fun m hm => sub_nonneg.mpr (h.spend m (mem_Icc.mp hm).1 n))
    (show n ∈ Icc 1 n from mem_Icc.mpr ⟨hn,le_rfl⟩)
  rw [net hn] at hle
  simpa [out,he] using hle

theorem Law.edge_le (h : Law R e) (ha : Arc a n) : e a n ≤ R := by
  refine le_trans ?_ ((h.spend a ha.1 n).trans (h.le_root ha.1))
  exact single_le_sum (fun m hm => h.pos _ _ (mem_succ.mp hm).1)
    (mem_succ.mpr ⟨ha,le_rfl⟩)

/-- A valid plan costs at most the initial mass, even for a flow with losses. -/
theorem Law.mass (h : Law R e) {f z : ℕ → ℝ} (hf : PeakLP.Feasible N f z)
    (hN : 0 < N) : ∑ n ∈ Icc 1 N, income R e n * f n ≤ R := by
  have vertex (n : ℕ) (hn : n ∈ Icc 1 N) :
      income R e n * f n + ∑ a ∈ pred n, e a n * z a ≤ income R e n * z n := by
    by_cases h1 : n = 1
    · subst n
      simp only [income_one,pred_one,sum_empty,add_zero]
      exact mul_le_mul_of_nonneg_left (hf.1 1 hn).2.1 h.root
    have h' : 1 < n := lt_of_le_of_ne (mem_Icc.mp hn).1 (Ne.symm h1)
    rw [income_gt _ _ h', sum_mul, sum_mul,← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have harc := mem_pred.mp ha
    rw [← mul_add,add_comm (f n)]
    exact mul_le_mul_of_nonneg_left
      (hf.2 a n harc.1 harc.lt (mem_Icc.mp hn).2 harc.dvd) (h.pos a n harc)
  have hs := sum_le_sum vertex
  rw [sum_add_distrib,sum_swap N (fun a n => e a n * z a)] at hs
  have hi (a : ℕ) : ∑ n ∈ succ a N, e a n * z a = out e a N * z a :=
    (sum_mul _ _ _).symm
  simp_rw [hi] at hs
  refine (le_sub_iff_add_le.mpr hs).trans ?_
  rw [← sum_sub_distrib]
  refine le_trans ?_ (net hN R e).le
  refine sum_le_sum fun n hn => ?_
  rw [← sub_mul]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (h.spend n (mem_Icc.mp hn).1 N))
    (hf.1 n hn).2.2

end PrimitiveGrowth.Flow

end
