module

public import Erdos892.Selection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for the mesh at distinct candidate outputs

Every candidate gets a summable weight, whether or not it is selected.
Input factorizations need not be unique.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

theorem fourth_pow {n : ℕ} (hn : 16 ≤ n) : n^4 ≤ (2:ℕ)^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (show 16*(n+1) ≤ 17*n by omega) 4
    rw [mul_pow,mul_pow] at h
    rw [pow_succ' 2 n]
    linarith [Nat.zero_le (n^4)]

theorem mesh_kernel {P t : ℕ} (hp : 16 ≤ P) (ht : t ≤ 4*(P+1)^2) :
    1/(2:ℝ)^P ≤ 512 * kernel t := by
  have h : t + 2 ≤ 18*P^2 := by nlinarith
  have hm := Nat.mul_le_mul (show t+1 ≤ 18*P^2 by omega) h
  have hv : (t+1)*(t+2) ≤ 512*2^P := by
    linarith [fourth_pow hp,Nat.zero_le (P^4)]
  have hr : ((t:ℝ)+1)*(t+2) ≤ 512*2^P := by exact_mod_cast hv
  unfold kernel
  field_simp
  linarith

theorem Book.Valid.mesh_le {b : Book} {D : ℕ} {s : Profile} {p : Slot}
    (h : b.Valid D) (hs : Admissible b.base s) (hp : p ∈ b.slots s) :
    mesh b.base s ≤ 512 * kernel (height (b.target p)) :=
  mesh_kernel ((by decide : 16 ≤ start).trans (h.late.trans (base_le _ _)))
    (h.target_bound hs hp)

theorem sum_kernel (X : ℕ) : ∑ n ∈ Icc 1 X, kernel (height n) ≤ 32 * loss X := by
  have hs : ∀ n ∈ Icc 1 X, height n ∈ range (height X+1) := fun _ hn =>
    mem_range.mpr (Nat.lt_succ_of_le (height_mono (mem_Icc.mp hn).2))
  rw [← sum_fiberwise_of_maps_to hs]
  refine le_trans (b := ∑ j ∈ range (height X+1), 16 * cap j) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    let s := (Icc 1 X).filter fun n => height n = j
    have hu : s ⊆ range (16^(j+1)) := by
      intro n hn
      rw [mem_range,← (mem_filter.mp hn).2]
      exact hi _
    have hc := (card_le_card hu).trans_eq (card_range _)
    refine le_trans (b := ∑ _n ∈ s, kernel j)
      (sum_le_sum fun n hn => le_of_eq (congrArg kernel (mem_filter.mp hn).2)) ?_
    rw [sum_const,nsmul_eq_mul,cap,← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (kernel_pos _).le
  · rw [← mul_sum]
    change 16 * _ ≤ 32 * cap (height X)
    linarith [cap_sum (height X)]

noncomputable def price (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact 2 * (if n ∈ A then 1 else 0) + 512 * kernel (height n)

theorem price_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ price A n := by
  classical
  unfold price
  split <;> linarith [kernel_pos (height n)]

theorem cost_total (A : Set ℕ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, price A n ≤ 2 * ((trunc A X).card:ℝ) + 16384 * loss X := by
  classical
  unfold price
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole]
  unfold trunc
  linarith [sum_kernel X]

end PrimitiveGrowth.Blocks

end
