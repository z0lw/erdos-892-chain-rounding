module

public import Erdos892.Simultaneous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite rows with prime-ratio inequalities

Only entries of the two finite vectors are needed. The rows are indexed
from one, whereas a sequence index l denotes its first l+1 terms.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.GrowthLP

open PeakLP

def Edges (N : ℕ) (f z : ℕ → ℝ) : Prop :=
  (∀ n ∈ Icc 1 N, 0 ≤ f n ∧ f n ≤ z n ∧ z n ≤ 1) ∧
  (∀ a p : ℕ, 0 < a → p.Prime → a*p ≤ N → z a + f (a*p) ≤ z (a*p))

theorem edges_iff {N : ℕ} {f z : ℕ → ℝ} : Edges N f z ↔ Feasible N f z := by
  constructor
  · rintro ⟨hb,hp⟩
    refine ⟨hb,fun a b ha => ?_⟩
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      rintro hl hu ⟨k,rfl⟩
      have hk : k ≠ 1 := by intro h;rw [h,mul_one] at hl;omega
      obtain ⟨p,hprime,d,he⟩ := Nat.exists_prime_and_dvd hk
      have he' : a*k = a*d*p := by rw [he];ring
      rw [he'] at hl hu ⊢
      have had : 0 < a*d := Nat.pos_of_mul_pos_right (ha.trans hl)
      have ht : a*d < a*d*p := by
        simpa using Nat.mul_lt_mul_of_pos_left hprime.one_lt had
      have ha' : a ≤ a*d := Nat.le_of_dvd had (dvd_mul_right _ _)
      have hs : z a ≤ z (a*d) := by
        rcases lt_or_eq_of_le ha' with hlt | heq
        · have ht' : a*d < a*k := ht.trans_eq he'.symm
          have he'' := ih _ ht' hlt (ht.le.trans hu) (dvd_mul_right _ _)
          exact (le_add_of_nonneg_right (hb _ (mem_Icc.mpr ⟨had,ht.le.trans hu⟩)).1).trans he''
        · exact (congrArg z heq).le
      exact (add_le_add_left hs _).trans (hp _ _ had hprime hu)
  · rintro ⟨hb,hs⟩
    exact ⟨hb,fun a p ha hp h => hs _ _ ha (by
      simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt ha) h (dvd_mul_right _ _)⟩

def Rows (b : ℕ → ℕ) (l N : ℕ) (t : ℝ) : Prop :=
  ∃ f z : Row N, Edges N (entry f) (entry z) ∧
    ∀ i ≤ l, t * ((i:ℝ)+1) ≤ ∑ n ∈ Icc 1 (min (b i) N), entry f n

theorem rows_iff {b : ℕ → ℕ} {l N : ℕ} {t : ℝ} :
    Rows b l N t ↔ Trial b l N t := by
  constructor
  · rintro ⟨f,z,h,hq⟩
    exact ⟨_,_,edges_iff.mp h,hq⟩
  · rintro ⟨f,z,h,hq⟩
    let F : Row N := fun a => f a.val
    let Z : Row N := fun a => z a.val
    have he {a : ℕ} (ha : a ∈ Icc 1 N) : entry F a = f a := entry_at F ha
    have hz {a : ℕ} (ha : a ∈ Icc 1 N) : entry Z a = z a := entry_at Z ha
    refine ⟨F,Z,edges_iff.mpr ⟨?_,?_⟩,?_⟩
    · intro a ha
      rw [he ha,hz ha]
      exact h.1 _ ha
    · intro a d ha hl hu hd
      have h1 := mem_Icc.mpr (show 1 ≤ a ∧ a ≤ N from ⟨ha,hl.le.trans hu⟩)
      have h2 := mem_Icc.mpr (show 1 ≤ d ∧ d ≤ N from ⟨ha.trans hl,hu⟩)
      rw [hz h1,he h2,hz h2]
      exact h.2 _ _ ha hl hu hd
    · intro i hi
      refine (hq i hi).trans_eq (sum_congr rfl fun n hn => ?_)
      exact (he (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,
        (mem_Icc.mp hn).2.trans (min_le_right _ _)⟩)).symm

theorem finite_score (b : ℕ → ℕ) (l : ℕ) :
    score b l = level (Rows b l (l+1)) := by
  unfold score optimum
  exact congrArg level (funext fun t => propext rows_iff.symm)

theorem fixed_rows {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ l, Rows b l (l+1) t := by
  constructor
  · intro h
    obtain ⟨t,ht,hu,f,z,hf,hq⟩ := plan_of_majorant Blocks.round_all hp h
    refine ⟨t/4,by positivity,by linarith,fun l => rows_iff.mpr (clip_trial (N := (range (l+1)).sup b) hu ?_)⟩
    let N := (range (l+1)).sup b
    refine (trial_iff (N := N)).mpr ⟨f,z,hf,fun i hi => ?_⟩
    have hle : b i ≤ N := le_sup (f := b) (mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [min_eq_left hle]
    exact hq i
  · rintro ⟨t,ht,hu,h⟩
    refine (clipped_iff Blocks.round_all hp).mpr ⟨t,ht,fun l => ?_⟩
    rw [finite_score]
    exact le_level ht hu (h l)

end PrimitiveGrowth.GrowthLP

end
