module

public import Erdos892.Windows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity of the leading factors

For fixed total height, separate the small complementary factor by
height and apply the theta estimate to the jump prime.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

namespace Window

noncomputable def heads (w : Window) : Finset ℕ := by
  classical
  exact (Ico (16^w.v) (16^(w.v+1))).filter fun d =>
    ∃ a p : ℕ, 0 < a ∧ height a ≤ allowance w.k ∧ p.Prime ∧ w.B ≤ height p ∧ a*p = d

def highPrimes (w : Window) (j : ℕ) :=
  (Icc (16^w.B) (16^(w.v+1-j))).filter Nat.Prime

def candidates (w : Window) (j : ℕ) :=
  (range (16^(j+1)) ×ˢ w.highPrimes j).image fun d => d.1*d.2

variable {w : Window} {d : ℕ}

theorem mem_heads : d ∈ w.heads ↔
    (16^w.v ≤ d ∧ d < 16^(w.v+1)) ∧
    ∃ a p : ℕ, 0 < a ∧ height a ≤ allowance w.k ∧ p.Prime ∧ w.B ≤ height p ∧ a*p = d := by
  classical
  rw [heads,mem_filter,mem_Ico]

theorem head_low (hd : d ∈ w.heads) : 16^w.v ≤ d := (mem_heads.mp hd).1.1

theorem head_pos (hd : d ∈ w.heads) : 0 < d := lt_of_lt_of_le (by positivity) (head_low hd)

theorem head_cover (w : Window) :
    w.heads ⊆ (range (allowance w.k+1)).biUnion w.candidates := by
  intro d hd
  obtain ⟨⟨_,hu⟩,a,p,ha,hj,hp,hb,rfl⟩ := mem_heads.mp hd
  have hjv : height a ≤ w.v :=
    (height_mono (Nat.le_mul_of_pos_right a hp.pos)).trans
      (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos ha hp.pos).ne' hu))
  have hu' : p ≤ 16^(w.v+1-height a) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^height a by positivity)
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
    exact (Nat.mul_le_mul_right _ (lo ha)).trans hu.le
  have hl := (Nat.pow_le_pow_right (by decide : 0 < 16) hb).trans (lo hp.pos)
  refine mem_biUnion.mpr ⟨height a,mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩
  exact mem_image.mpr ⟨(a,p),mem_product.mpr ⟨mem_range.mpr (hi a),
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu'⟩,hp⟩⟩,rfl⟩

theorem candidate_bound (w : Window) {j : ℕ} (hj : j ≤ allowance w.k) :
    (w.candidates j).card * w.B ≤ 16^(w.v+2) := by
  have hb : (w.highPrimes j).card * w.B ≤ 16^(w.v+1-j) := by
    refine large_prime_count fun p hp => ?_
    exact ⟨(mem_filter.mp hp).2,mem_Icc.mp (mem_filter.mp hp).1⟩
  have hv : j ≤ w.v := by
    have := w.le_v
    have := w.many
    have := fits_width w.late
    omega
  refine (Nat.mul_le_mul_right w.B card_image_le).trans ?_
  rw [card_product,card_range,mul_assoc]
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [← pow_add,show (j+1)+(w.v+1-j) = w.v+2 by omega]

theorem head_count (w : Window) : w.heads.card * w.B ≤ (allowance w.k+1)*16^(w.v+2) := by
  have hh := (card_le_card (head_cover w)).trans card_biUnion_le
  refine (Nat.mul_le_mul_right w.B hh).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun j hj => candidate_bound w (Nat.le_of_lt_succ (mem_range.mp hj))).trans ?_
  rw [sum_const,card_range,smul_eq_mul]

theorem heads_small (w : Window) : w.heads.card * 32 ≤ w.Y := by
  apply Nat.le_of_mul_le_mul_right _ w.B_pos
  rw [mul_right_comm]
  refine (Nat.mul_le_mul (head_count w) (by decide : 32 ≤ 16^2)).trans ?_
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (allowance_le w.late))).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left w.Y w.base_low)
  rw [Y,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := w.scale_eq
  have := w.late
  omega

end Window

end PrimitiveGrowth.Blocks

end
