module

public import Erdos892.UniqueLabel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decomposition at the last unbridged height

A height is unbridged when every strictly smaller occupied height is
too small to supply the starting precision of its digits. Remove just
one prime at the last such height, retaining any tie in the tail.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def Jump (n p : ℕ) : Prop :=
  ∀ r ∈ n.primeFactors, height r < height p → height r < 2*offset (height p)

structure Last (n p : ℕ) : Prop where
  mem : p ∈ n.primeFactors
  gap : Jump n p
  top : ∀ r ∈ n.primeFactors, Jump n r → height r ≤ height p

def earlier (n p : ℕ) := n.primeFactors.filter fun r => height r < height p

def later (n p : ℕ) := (n.primeFactors.filter fun r => ¬height r < height p).erase p

def leading (n p : ℕ) := (∏ r ∈ earlier n p, r) * p

variable {n p r H : ℕ}

theorem Late.last_jump (hn : Late H n) (hne : n ≠ 1) : ∃ p, Last n p := by
  classical
  have h : n.primeFactors.Nonempty := by
    by_contra! he
    have hh := Nat.prod_primeFactors_of_squarefree hn.sq
    rw [he,prod_empty] at hh
    exact hne hh.symm
  obtain ⟨p,hp,hm⟩ := exists_min_image n.primeFactors height h
  have hj : Jump n p := fun _ hr hl => (not_lt_of_ge (hm _ hr) hl).elim
  obtain ⟨q,hq,hu⟩ := exists_max_image (n.primeFactors.filter (Jump n)) height
    ⟨p,mem_filter.mpr ⟨hp,hj⟩⟩
  exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,
    fun _ hr hh => hu _ (mem_filter.mpr ⟨hr,hh⟩)⟩

theorem earlier_sub (n p : ℕ) : earlier n p ⊆ n.primeFactors := filter_subset _ _
theorem later_sub (n p : ℕ) : later n p ⊆ n.primeFactors :=
  (erase_subset _ _).trans (filter_subset _ _)

theorem later_level (hr : r ∈ later n p) : height p ≤ height r :=
  Nat.le_of_not_lt (mem_filter.mp (mem_of_mem_erase hr)).2

theorem later_mem (hr : r ∈ n.primeFactors) (hl : height p < height r) : r ∈ later n p := by
  exact mem_erase.mpr ⟨fun h => by rw [h] at hl;omega,mem_filter.mpr ⟨hr,hl.not_gt⟩⟩

theorem Last.link (h : Last n p) (hr : r ∈ later n p) (hl : height p < height r) :
    ∃ q ∈ n.primeFactors, height q < height r ∧ 2*offset (height r) ≤ height q := by
  have hh : ¬Jump n r := fun hj => (h.top r (later_sub n p hr) hj).not_gt hl
  unfold Jump at hh
  push Not at hh
  exact hh

theorem earlier_pos (n p : ℕ) : 0 < ∏ r ∈ earlier n p, r :=
  prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (earlier_sub n p hr)).pos

theorem Last.front_pos (h : Last n p) : 0 < leading n p :=
  Nat.mul_pos (earlier_pos _ _) (Nat.prime_of_mem_primeFactors h.mem).pos

theorem Last.split (h : Last n p) (hn : Squarefree n) :
    leading n p * (∏ r ∈ later n p, r) = n := by
  have hp : p ∈ n.primeFactors.filter (fun r => ¬height r < height p) :=
    mem_filter.mpr ⟨h.mem,lt_irrefl _⟩
  rw [leading,mul_assoc,later,mul_prod_erase _ (fun r => r) hp,earlier,prod_filter_mul_prod_filter_not]
  exact Nat.prod_primeFactors_of_squarefree hn

theorem Last.early_bound (h : Last n p) (hn : Late H n) (hH : start ≤ H)
    {k : ℕ} (hk : 64 ≤ k) (hu : height p < 16^(8*(k+1))) :
    height (∏ r ∈ earlier n p, r) ≤ allowance k := by
  have hs : Thin n.primeFactors height := hn.sparse hH
  have he : ∀ r ∈ earlier n p, height r < 2*offset (height p) :=
    fun r hr => h.gap r (earlier_sub n p hr) (mem_filter.mp hr).2
  refine height_bound ((product_upper (hs.sub (earlier_sub n p)) he
    (v := fun r => r) (fun r _ => (hi r).le)).trans ?_)
  exact Nat.pow_le_pow_right (by decide) (offset_allowance hk hu)

def cutoff (D : ℕ) := 16^(8*(D+64))

theorem cutoff_start (D : ℕ) : start ≤ cutoff D :=
  (by decide : start ≤ 16^7).trans
    (Nat.pow_le_pow_right (by decide) (show 7 ≤ 8*(D+64) by omega))

theorem locate {D J : ℕ} (hj : cutoff D ≤ J) :
    ∃ k q : ℕ, 64 ≤ k ∧ D+4 ≤ k ∧ 16^4 ≤ q ∧ q < 16^12 ∧
      startAt k q ≤ J ∧ J < startAt k q + width k ∧ J < 16^(8*(k+1)) := by
  let k := height J / 8
  have hhi := height_lower (show 16^(8*(D+64)) ≤ J from hj)
  have hk : 64 ≤ k := by unfold k;omega
  have hp : 0 < J := lt_of_lt_of_le (by unfold cutoff;positivity) hj
  have hl : 16^(8*k) ≤ J :=
    (Nat.pow_le_pow_right (by decide) (by unfold k;omega)).trans (lo hp)
  have hu : J < 16^(8*(k+1)) :=
    (hi J).trans_le (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  refine ⟨k,J/width k,hk,by unfold k;omega,?_,?_,Nat.div_mul_le_self _ _,
    Nat.lt_div_mul_add (width_pos k),hu⟩
  · rw [Nat.le_div_iff_mul_le (width_pos k),width_low hk]
    exact hl
  · rw [Nat.div_lt_iff_lt_mul (width_pos k),width_high hk]
    exact hu

theorem Last.find_window {D : ℕ} (h : Last n p) (hn : Late (cutoff D) n) :
    ∃ w : Window, D+4 ≤ w.k ∧ w.B ≤ height p ∧ height p < 2*w.B ∧
      leading n p ∈ w.heads := by
  obtain ⟨k,q,hk,hd,hq,hq',hl,hu,hhi⟩ := locate (hn.2 _ h.mem)
  have hw := h.early_bound hn (cutoff_start D) hk hhi
  have hp := Nat.prime_of_mem_primeFactors h.mem
  have hv : height (∏ r ∈ earlier n p, r) + height p ≤ height (leading n p) ∧
      height (leading n p) ≤ height (∏ r ∈ earlier n p, r) + height p + 1 :=
    height_mul (earlier_pos _ _) hp.pos
  have h1 : startAt k q ≤ height (leading n p) := by omega
  have h2 : height (leading n p) ≤ startAt k q + 2*width k := by
    have := fits_width hk
    omega
  let w : Window := ⟨k,q,height (leading n p),hk,hq,hq',h1,h2⟩
  have hm : 16^4 * width k ≤ startAt k q := w.many
  refine ⟨w,hd,hl,(show height p < 2*startAt k q by omega),Window.mem_heads.mpr ?_⟩
  exact ⟨⟨lo h.front_pos,hi _⟩,_,p,earlier_pos n p,hw,hp,hl,rfl⟩

end PrimitiveGrowth.Blocks

end
