module

public import Erdos892.WindowEstimates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A budget for thin families of exceptions

One uniform calculation handles the omitted primes, products of two
nearby primes and products of three primes in a common height.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def exceptional (T : ℕ → Finset ℕ) (H : ℕ) := {n : ℕ | ∃ h, H ≤ h ∧ n ∈ T h}

theorem cap_sum (n : ℕ) : ∑ j ∈ range (n+1), cap j ≤ 2 * cap n := by
  induction n with
  | zero => simp;linarith [cap_pos 0]
  | succ n ih =>
    rw [sum_range_succ]
    linarith [shift n,cap_pos n]

theorem small_count {s : Finset ℕ} {a h : ℕ} (hh : 1 ≤ h)
    (ha : a ≤ 3) (h0 : 256 * 4096 * 4 * 5 ≤ h)
    (hc : s.card * h^3 ≤ 4096 * 16^(a*h)) :
    (s.card:ℝ) ≤ cap (a*h) / 256 := by
  have hc' : (s.card:ℝ)*(h:ℝ)^3 ≤ 4096 * (16:ℝ)^(a*h) := by exact_mod_cast hc
  have h1 : ((a*h:ℕ):ℝ)+1 ≤ 4*(h:ℝ) := by
    exact_mod_cast (show a*h+1 ≤ 4*h by nlinarith)
  have h2 : ((a*h:ℕ):ℝ)+2 ≤ 5*(h:ℝ) := by
    exact_mod_cast (show a*h+2 ≤ 5*h by nlinarith)
  have he : ((a*h:ℕ):ℝ)+1 > 0 := by positivity
  have hh' : 256 * 4096 * 4 * 5 ≤ (h:ℝ) := by exact_mod_cast h0
  unfold cap kernel
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < h by exact_mod_cast hh)
  have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hg := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (s.card:ℝ) * h)
  have ht := mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (16:ℝ)^(a*h))
  linarith

/-- A single lower height suffices for all three estimates. -/
def start : ℕ := 256 * 4096 * 4 * 5

theorem start_pos : 1 ≤ start := by decide

theorem tail_budget {T : ℕ → Finset ℕ} {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 3)
    (hl : ∀ h, start ≤ h → ∀ n ∈ T h, 16^(a*h) ≤ n)
    (hc : ∀ h, start ≤ h → (T h).card * h^3 ≤ 4096 * 16^(a*h)) :
    Budget (exceptional T start) (1/8) := by
  refine ⟨by norm_num,fun n => ?_⟩
  let s := (range (n+2)).filter fun h => start ≤ h ∧ a*h ≤ n+1
  have cover : ∀ x ∈ trunc (exceptional T start) (16^(n+1)), ∃ h ∈ s, x ∈ T h := by
    intro x hx
    obtain ⟨⟨_,hu⟩,h,hh,hm⟩ := mem_trunc.mp hx
    have hh' : a*h ≤ n+1 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 16)).mp ((hl _ hh _ hm).trans hu)
    have hb : h < n+2 :=
      Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left h ha).trans hh')
    exact ⟨h,mem_filter.mpr ⟨mem_range.mpr hb,hh,hh'⟩,hm⟩
  have hcard (h : ℕ) (hh : h ∈ s) : ((T h).card:ℝ) ≤ cap (a*h) / 256 := by
    have hstart := (mem_filter.mp hh).2.1
    exact small_count (start_pos.trans hstart) ha' hstart (hc _ hstart)
  refine (tally _ _ cover hcard).trans ?_
  have hs : ∑ h ∈ s, cap (a*h) ≤ ∑ j ∈ range (n+2), cap j := by
    have hf : Set.InjOn (fun h => a*h) (s : Set ℕ) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he
    have hi : s.image (fun h => a*h) ⊆ range (n+2) := by
      intro j hj
      obtain ⟨h,hh,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hh).2.2)
    exact sum_le_sum_of_injOn (g := cap) (fun h => a*h) hf hi (fun _ _ => le_rfl)
      (fun j _ _ => (cap_pos j).le)
  rw [← sum_div]
  linarith [hs.trans (cap_sum (n+1)),cap_upper n]

theorem tail_large {T : ℕ → Finset ℕ}
    (h : ∀ k, start ≤ k → ∀ n ∈ T k, 16^k ≤ n) :
    ∀ n ∈ exceptional T start, 1 < n := by
  rintro n ⟨k,hk,hn⟩
  exact (one_lt_pow₀ (by decide : 1 < (16:ℕ)) (Nat.ne_of_gt (start_pos.trans hk))).trans_le
    (h _ hk _ hn)

theorem cube_le {h : ℕ} (hh : start ≤ h) : h^3 ≤ (2:ℕ)^h := by
  have hu : 16 ≤ h := (by decide : 16 ≤ start).trans hh
  clear hh
  induction h, hu using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ' 2 h]
    have he : (h+1)^3 ≤ 2*h^3 := by
      nlinarith [Nat.mul_le_mul_right (h^2) hh,Nat.mul_le_mul_right h hh]
    exact he.trans (Nat.mul_le_mul_left _ ih)

end PrimitiveGrowth.Blocks

end
