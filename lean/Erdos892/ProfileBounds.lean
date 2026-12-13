module

public import Erdos892.PrimeWords
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summable digit shifts and polynomial height bounds
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def Thin {α : Type*} (s : Finset α) (g : α → ℕ) :=
  ∀ j, (s.filter fun a => g a = j).card ≤ 2

theorem Thin.sub {α : Type*} {s t : Finset α} {g : α → ℕ}
    (ht : Thin t g) (hs : s ⊆ t) : Thin s g :=
  fun j => (card_le_card (filter_subset_filter _ hs)).trans (ht j)

theorem Thin.card_le {α : Type*} {s : Finset α} {g : α → ℕ} (hs : Thin s g)
    {N : ℕ} (hu : ∀ a ∈ s, g a < N) : s.card ≤ 2*N := by
  have hm : ∀ a ∈ s, g a ∈ range N := fun a h => mem_range.mpr (hu a h)
  rw [card_eq_sum_ones,← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (g := fun _ => (2:ℕ)) (fun j _ => ?_)).trans ?_
  · rw [← card_eq_sum_ones];exact hs j
  · simp [Nat.mul_comm]

theorem Thin.kernel_sum_le {α : Type*} {s : Finset α} {g : α → ℕ} (hs : Thin s g) :
    ∑ a ∈ s, kernel (g a) ≤ 2 := by
  let N := s.sup g + 1
  have hm : ∀ a ∈ s, g a ∈ range N :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le (le_sup ha))
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ j ∈ range N, 2 * kernel j) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    refine le_trans (b := ∑ _a ∈ s with g _a = j, kernel j)
      (sum_le_sum fun a ha => le_of_eq (congrArg kernel (mem_filter.mp ha).2)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs j) (kernel_pos _).le
  · rw [← mul_sum]
    linarith [kernel_sum N]

def offset (h : ℕ) : ℕ := 8*(height h + 1) + 4

theorem offset_mono : Monotone offset :=
  fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (height_mono h) _)) _

theorem offset_small {h : ℕ} (hh : start ≤ h) : offset h ≤ h := by
  have he : ∀ n : ℕ, 16*n ≤ 16^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ']
      have hp : 1 ≤ 16^n := Nat.one_le_pow _ _ (by decide)
      by_cases hn : n = 0
      · subst n;decide
      · omega
  have hu : 24 ≤ h := (by decide : 24 ≤ start).trans hh
  have hv := (he (height h)).trans (lo (show 0 < h by omega))
  unfold offset
  omega

noncomputable def delta (h : ℕ) : ℝ := 1 / 2^(offset h)

theorem delta_pos (h : ℕ) : 0 < delta h := by unfold delta;positivity

theorem delta_le (h : ℕ) : delta h ≤ kernel h / 8 := by
  have hu : (h:ℝ)+1 ≤ 16 ^ (height h+1) := by
    exact_mod_cast (show h+1 ≤ 16^(height h+1) from hi h)
  have hv : (h:ℝ)+2 ≤ 2 * 16 ^ (height h+1) := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hp := mul_le_mul hu hv (by positivity) (by positivity)
  have he : (2:ℝ)^offset h = 16 * (16^(height h+1))^2 := by
    rw [offset,pow_add,pow_mul,show (2:ℝ)^8 = 16^2 by norm_num,← pow_mul,
      Nat.mul_comm 2,pow_mul]
    ring
  unfold delta kernel
  rw [he]
  field_simp
  nlinarith

noncomputable def cost (s : Profile) := ∑ a ∈ s, delta a.h

theorem cost_le {s : Profile} (hs : Thin s Cell.h) : cost s ≤ 1/4 := by
  refine (sum_le_sum (s := s) (fun a _ => delta_le a.h)).trans ?_
  rw [← sum_div]
  linarith [hs.kernel_sum_le]

theorem cost_nonneg (s : Profile) : 0 ≤ cost s :=
  sum_nonneg fun _ _ => (delta_pos _).le

theorem cost_insert {a : Cell} {s : Profile} (ha : a ∉ s) :
    cost (insert a s) = delta a.h + cost s := sum_insert ha

theorem product_upper {α : Type*} {s : Finset α} {g : α → ℕ} (hs : Thin s g)
    {N : ℕ} (hg : ∀ a ∈ s, g a < N) {v : α → ℕ}
    (hv : ∀ a ∈ s, v a ≤ 16^(g a+1)) :
    ∏ a ∈ s, v a ≤ 16^(2*N^2) := by
  refine (prod_le_prod (g := fun _ => (16:ℕ)^N) (s := s) fun a ha =>
    (hv a ha).trans (Nat.pow_le_pow_right (by decide) (hg a ha))).trans ?_
  rw [prod_const,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left N (hs.card_le hg)).trans_eq (by ring)

end PrimitiveGrowth.Blocks

end
