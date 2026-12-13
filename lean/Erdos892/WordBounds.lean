module

public import Erdos892.ProfileBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Substituting another word of the same profile costs a factor at most two
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

variable {s t : Profile} {a : Cell} {u v : Word} {i j N : ℕ}

theorem word_thin (hs : Thin s Cell.h) (hu : u ∈ words s) :
    Thin u (fun d => d.1.h) := by
  intro h
  rw [← (mem_words.mp hu).2] at hs
  have hc := hs h
  rw [domain,filter_image,card_image_of_injOn ((mem_words.mp hu).1.hered (filter_subset _ _)).2]
    at hc
  exact hc

theorem weight_upper (hs : Thin s Cell.h) (hu : u ∈ words s)
    (hb : ∀ a ∈ s, a.h < N) : weight u ≤ 16^(2*N^2) := by
  refine product_upper (word_thin hs hu) (fun d hd => hb _ (cell_mem hu hd)) ?_
  intro d hd
  rw [← (mem_words.mp hu).1.height_eq hd]
  exact (hi _).le

theorem weight_insert (ha : a ∉ s) (hu : u ∈ words s) (i : ℕ) :
    weight (insert (a,i) u) = a.letter i * weight u :=
  prod_insert (f := value) (fun h => ha (cell_mem hu h))

theorem split_word (hu : u ∈ words (insert a s)) :
    ∃ i < a.size, ∃ w ∈ words s, insert (a,i) w = u := by
  obtain ⟨i,hi⟩ := digit_exists hu (mem_insert_self a s)
  exact ⟨i,(mem_words.mp hu).1.1 _ hi,_,restrict_word (subset_insert _ _) hu,peel hu hi⟩

theorem close_letters (hh : start ≤ a.h) (hi : i < a.size) (hj : j < a.size) :
    (1 - delta a.h) * (a.letter i:ℝ) ≤ (a.letter j:ℝ) := by
  have hh' : 2^offset a.h * 4^a.h ≤ a.letter i := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (offset_small hh))).trans ?_
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (by decide : 2*4 ≤ 16) a.h).trans
      (band_bounds (mem_filter.mp (Cell.mem hi)).1).1
  have h' : (2:ℝ)^offset a.h * 4^a.h ≤ (a.letter i:ℝ) := by exact_mod_cast hh'
  have hr : (4:ℝ)^a.h ≤ delta a.h * (a.letter i:ℝ) := by
    unfold delta
    field_simp
    linarith
  have he : (a.letter i:ℝ) ≤ a.letter j + (4:ℝ)^a.h := by
    exact_mod_cast (Cell.near hi hj).le
  linarith

theorem close_words (hs : Thin s Cell.h) (hh : ∀ a ∈ s, start ≤ a.h)
    (hu : u ∈ words s) (hv : v ∈ words s) :
    (1 - cost s) * (weight u:ℝ) ≤ (weight v:ℝ) := by
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    rw [words_empty,mem_singleton] at hu hv
    simp [hu,hv,cost]
  | @insert a t ha ih =>
    obtain ⟨i,hi,u',hu',rfl⟩ := split_word hu
    obtain ⟨j,hj,v',hv',rfl⟩ := split_word hv
    have he := close_letters (hh _ (mem_insert_self _ _)) hi hj
    have hle := ih (hs.sub (subset_insert _ _))
      (fun x hx => hh x (mem_insert_of_mem hx)) hu' hv'
    have hc := cost_le hs
    rw [cost_insert ha] at hc
    have ht := cost_nonneg t
    have hd := (delta_pos a.h).le
    have hm := mul_le_mul he hle
      (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    rw [cost_insert ha,weight_insert ha hu',weight_insert ha hv',Nat.cast_mul,Nat.cast_mul]
    refine le_trans ?_ hm
    have hp := mul_nonneg (mul_nonneg hd ht)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (a.letter i)) (Nat.cast_nonneg (weight u')))
    linarith

theorem weight_close (hs : Thin s Cell.h) (hh : ∀ a ∈ s, start ≤ a.h)
    (hu : u ∈ words s) (hv : v ∈ words s) : weight u ≤ 2*weight v := by
  have hc := close_words hs hh hu hv
  have h := mul_le_mul_of_nonneg_right (cost_le hs) (Nat.cast_nonneg (α := ℝ) (weight u))
  have he : (weight u:ℝ) ≤ 2 * weight v := by linarith [Nat.cast_nonneg (α := ℝ) (weight u)]
  exact_mod_cast he

end PrimitiveGrowth.Blocks

end
