module

public import Erdos892.FlowCriteria
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary reciprocal-square budget for all prime steps
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

/-- Keep 2 and 3 exact. Among the remaining multipliers it suffices to sum over odds. -/
def candidates (N : ℕ) : Finset ℕ :=
  insert 2 (insert 3 ((range N).image fun k => 2*k+5))

theorem mem_candidates {p N : ℕ} (hp : p.Prime) (h : p ≤ N) : p ∈ candidates N := by
  rcases hp.eq_two_or_odd with he|he
  · simp [candidates,he]
  have h2 := hp.two_le
  by_cases h3 : p = 3
  · simp [candidates,h3]
  refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨(p-5)/2,?_,?_⟩))
  · rw [mem_range]; omega
  · omega

noncomputable def rem (k : ℕ) : ℝ := 1 / (4 * ((k:ℝ)+2))

theorem odd_charge (k : ℕ) :
    1 / (↑(2*k+5 : ℕ) : ℝ)^2 ≤ rem k - rem (k+1) := by
  unfold rem
  push_cast
  field_simp
  linarith

theorem candidates_bound (N : ℕ) : ∑ p ∈ candidates N, 1 / (p:ℝ)^2 ≤ 35/72 := by
  let s := (range N).image fun k => 2*k+5
  have h2 : 2 ∉ insert 3 s := by
    simp only [mem_insert, s,mem_image]
    rintro (h|⟨k,_,he⟩) <;> omega
  have h3 : 3 ∉ s := by
    intro h
    obtain ⟨k,_,he⟩ := mem_image.mp h
    omega
  rw [candidates,sum_insert h2,sum_insert h3,sum_image (by
    intro a _ b _ he
    change 2*a+5 = 2*b+5 at he
    omega)]
  have ht := sum_le_sum (s := range N) fun k _ => odd_charge k
  rw [sum_range_sub'] at ht
  have hh : 0 ≤ rem N := by unfold rem; positivity
  have hg : rem 0 = 1/8 := by norm_num [rem]
  norm_num only [Nat.cast_ofNat]
  linarith

theorem successor_bound {a : ℕ} (ha : 0 < a) (N : ℕ) :
    ∑ n ∈ succ a N, 1 / (n:ℝ)^2 ≤ (35/72) / (a:ℝ)^2 := by
  have h : succ a N ⊆ (candidates N).image (fun p => a*p) := by
    intro n hn
    obtain ⟨⟨_,p,hp,rfl⟩,hu⟩ := mem_succ.mp hn
    exact mem_image.mpr ⟨p,mem_candidates hp ((Nat.le_mul_of_pos_left p ha).trans hu),rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg h (fun n _ _ => by positivity)).trans ?_
  rw [sum_image (by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left ha he)]
  have hu := div_le_div_of_nonneg_right (candidates_bound N) (sq_nonneg (a:ℝ))
  rw [sum_div] at hu
  simpa only [Nat.cast_mul,mul_pow,div_div_eq_mul_div,div_div,mul_comm] using hu

end PrimitiveGrowth.Flow

end
