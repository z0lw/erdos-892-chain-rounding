module

public import Erdos892.PrimeCells
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional products at a common height
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def pairs (h : ℕ) :=
  (band h ×ˢ range (4^h)).image fun e => e.1 * (e.1+e.2)

def triples (h : ℕ) :=
  (band h ×ˢ band h ×ˢ band h).image fun e => e.1 * (e.2.1 * e.2.2)

theorem pair_lb {h d : ℕ} (hd : d ∈ pairs h) : 16^(2*h) ≤ d := by
  obtain ⟨⟨p,i⟩,hi,rfl⟩ := mem_image.mp hd
  have hl := (band_bounds (mem_product.mp hi).1).1
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul hl (hl.trans (Nat.le_add_right _ _))

theorem triple_lb {h d : ℕ} (hd : d ∈ triples h) : 16^(3*h) ≤ d := by
  obtain ⟨⟨p,q,r⟩,hi,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,hqr⟩ := mem_product.mp hi
  obtain ⟨hq,hr⟩ := mem_product.mp hqr
  rw [show 3*h=h+(h+h) by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (band_bounds hp).1
    (Nat.mul_le_mul (band_bounds hq).1 (band_bounds hr).1)

theorem pair_budget : Budget (exceptional pairs start) (1/8) := by
  refine tail_budget (a := 2) (by decide) (by decide) (fun _ _ _ hd => pair_lb hd) ?_
  intro h hh
  have he : (band h).card ≤ 16^(h+1) := by
    have hb := card_le_card (filter_subset Nat.Prime (Ico (16^h) (16^(h+1))))
    rw [Nat.card_Ico] at hb
    exact hb.trans (Nat.sub_le _ _)
  have hc : (pairs h).card ≤ 16^(h+1)*4^h := by
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ he
  refine (Nat.mul_le_mul hc (cube_le hh)).trans ?_
  rw [pow_succ' 16 h,mul_assoc (16:ℕ),mul_assoc (16:ℕ),← mul_pow,← mul_pow,
    two_mul,pow_add,← mul_pow]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) h)

theorem triple_budget : Budget (exceptional triples start) (1/8) := by
  refine tail_budget (a := 3) (by decide) (by decide) (fun _ _ _ hd => triple_lb hd) ?_
  intro h _
  have hc : (triples h).card ≤ (band h).card ^ 3 := by
    refine card_image_le.trans ?_
    rw [card_product,card_product]
    apply le_of_eq
    ring
  refine (Nat.mul_le_mul_right (h^3) hc).trans ?_
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left (band_count h) 3).trans ?_
  rw [pow_succ' 16 h,mul_pow,← pow_mul,mul_comm h]
  exact le_rfl

theorem pair_large : ∀ d ∈ exceptional pairs start, 1 < d :=
  tail_large fun h _ _ hd =>
    (Nat.pow_le_pow_right (by decide) (by omega : h ≤ 2*h)).trans (pair_lb hd)

theorem triple_large : ∀ d ∈ exceptional triples start, 1 < d :=
  tail_large fun h _ _ hd =>
    (Nat.pow_le_pow_right (by decide) (by omega : h ≤ 3*h)).trans (triple_lb hd)

theorem letters_pair {a : Cell} {i j : ℕ} (hi : i < a.size) (hj : j < a.size) :
    a.letter i * a.letter j ∈ pairs a.h := by
  have gen {x y : ℕ} (hx : x < a.size) (hy : y < a.size)
      (hle : a.letter x ≤ a.letter y) : a.letter x * a.letter y ∈ pairs a.h := by
    have h := Cell.near hy hx
    refine mem_image.mpr ⟨(a.letter x,a.letter y - a.letter x),
      mem_product.mpr ⟨(mem_filter.mp (Cell.mem hx)).1,mem_range.mpr ?_⟩,?_⟩
    · dsimp;omega
    · dsimp;rw [Nat.add_sub_of_le hle]
  rcases le_total (a.letter i) (a.letter j) with hl | hl
  · exact gen hi hj hl
  · rw [mul_comm]; exact gen hj hi hl

end PrimitiveGrowth.Blocks

end
