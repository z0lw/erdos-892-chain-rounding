module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simultaneous rounding for a quadratic expression

On a finite poset give each vertex a number in [0,1]. Its contribution is
its weight times one minus the total weight of all strict successors.
The minimal vertices with positive contribution are an antichain. On every
order ideal, their number is at least the sum of contributions on the ideal.
Only the first index of a penalty is restricted to the ideal.

The order is a relation on an ambient type. The ranking hypothesis need
only hold on the finite ground set. This lets us use divisibility directly
on the positive part of the natural numbers.
-/

open Finset

namespace Quadratic

variable {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
  (s : Finset α) (w : α → ℝ)

/-- Strict successors in the whole finite ground set. -/
def above (a : α) : Finset α := s.filter fun b => r a b ∧ b ≠ a

/-- The contribution of one vertex. Negative contributions are allowed. -/
noncomputable def term (a : α) : ℝ := w a * (1 - ∑ b ∈ above r s a, w b)

/-- Total quadratic score on a test set. -/
noncomputable def score (t : Finset α) : ℝ := ∑ a ∈ t, term r s w a

/-- Minimal vertices among those with strictly positive contribution. -/
noncomputable def pick : Finset α := by
  classical
  exact s.filter fun a => 0 < term r s w a ∧
    ∀ b ∈ s, r b a → 0 < term r s w b → b = a

theorem mem_pick {a : α} : a ∈ pick r s w ↔ a ∈ s ∧ 0 < term r s w a ∧
    ∀ b ∈ s, r b a → 0 < term r s w b → b = a := by
  classical
  simp only [pick, mem_filter]

theorem pick_subset : pick r s w ⊆ s :=
  fun _ ha => ((mem_pick r s w).mp ha).1

theorem pick_antichain {a b : α} (ha : a ∈ pick r s w) (hb : b ∈ pick r s w)
    (hab : r a b) : a = b :=
  let ha' := (mem_pick r s w).mp ha
  ((mem_pick r s w).mp hb).2.2 a ha'.1 hab ha'.2.1

private theorem term_le (hw : ∀ b ∈ s, 0 ≤ w b) {a : α} (ha : a ∈ s) :
    term r s w a ≤ w a := by
  have hn : 0 ≤ ∑ b ∈ above r s a, w b :=
    sum_nonneg fun b hb => hw b (mem_filter.mp hb).1
  exact mul_le_of_le_one_right (hw a ha) (sub_le_self _ hn)

/-- One positive vertex together with all its strict successors has
total *positive* contribution at most one. -/
theorem charge_le_one (hr : ∀ a ∈ s, r a a)
    (hw : ∀ b ∈ s, 0 ≤ w b ∧ w b ≤ 1) {a : α} (ha : a ∈ s)
    (hp : 0 < term r s w a) :
    (∑ b ∈ s, if r a b then max (term r s w b) 0 else 0) ≤ 1 := by
  have ha' : a ∈ s.filter (r a) := mem_filter.mpr ⟨ha, hr a ha⟩
  have he : (s.filter (r a)).erase a = above r s a := by
    ext b
    simp only [mem_erase, mem_filter, above]
    tauto
  have hpos : 0 < 1 - ∑ b ∈ above r s a, w b := by
    by_contra! h
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (hw a ha).1 h)
  rw [← sum_filter, ← sum_erase_add _ _ ha', he, max_eq_left hp.le]
  have hl : (∑ b ∈ above r s a, max (term r s w b) 0) ≤ ∑ b ∈ above r s a, w b := by
    refine sum_le_sum fun b hb => ?_
    have hb' : b ∈ s := (mem_filter.mp hb).1
    exact max_le (term_le r s w (fun c hc => (hw c hc).1) hb') (hw b hb').1
  have ht : term r s w a ≤ 1 - ∑ b ∈ above r s a, w b :=
    mul_le_of_le_one_left hpos.le (hw a ha).2
  exact (add_le_add hl ht).trans_eq (add_sub_cancel _ _)

/-- Each positive vertex is above a selected vertex. -/
theorem exists_pick_below (hr : ∀ a ∈ s, r a a)
    (ht : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c)
    (rank : α → ℕ) (hk : ∀ a ∈ s, ∀ b ∈ s, r a b → a ≠ b → rank a < rank b)
    {b : α} (hb : b ∈ s) (hp : 0 < term r s w b) :
    ∃ a ∈ pick r s w, r a b := by
  classical
  let t := s.filter fun a => r a b ∧ 0 < term r s w a
  have hn : t.Nonempty := ⟨b, mem_filter.mpr ⟨hb, hr b hb, hp⟩⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image t rank hn
  obtain ⟨has, hab, hap⟩ := mem_filter.mp ha
  refine ⟨a, (mem_pick r s w).mpr ⟨has, hap, ?_⟩, hab⟩
  intro c hc hca hcp
  by_contra hne
  have hc' : c ∈ t := mem_filter.mpr ⟨hc, ht c hc a has b hb hca hab, hcp⟩
  exact (hk c hc a has hca hne).not_ge (hmin c hc')

/-- A single output dominates the quadratic scores on *every* order ideal. -/
theorem round (hr : ∀ a ∈ s, r a a)
    (ht : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, r a b → r b c → r a c)
    (rank : α → ℕ) (hk : ∀ a ∈ s, ∀ b ∈ s, r a b → a ≠ b → rank a < rank b)
    (hw : ∀ b ∈ s, 0 ≤ w b ∧ w b ≤ 1)
    (t : Finset α) (hts : t ⊆ s) (hi : ∀ a ∈ s, ∀ b ∈ t, r a b → a ∈ t) :
    score r s w t ≤ ((t ∩ pick r s w).card : ℝ) := by
  classical
  let u := t ∩ pick r s w
  let c (a b : α) : ℝ := if r a b then max (term r s w b) 0 else 0
  have hc (a b : α) : 0 ≤ c a b := by
    dsimp [c]
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hh (b : α) (hb : b ∈ t) : term r s w b ≤ ∑ a ∈ u, c a b := by
    by_cases hp : 0 < term r s w b
    · obtain ⟨a, ha, hab⟩ :=
        exists_pick_below r s w hr ht rank hk (hts hb) hp
      have hau : a ∈ u := mem_inter.mpr ⟨hi a (pick_subset r s w ha) b hb hab, ha⟩
      have : c a b = term r s w b := by simp [c, hab, max_eq_left hp.le]
      exact this.symm.le.trans (single_le_sum (f := fun a => c a b) (fun a _ => hc a b) hau)
    · exact (le_of_not_gt hp).trans (sum_nonneg fun a _ => hc a b)
  calc
    score r s w t ≤ ∑ b ∈ t, ∑ a ∈ u, c a b := sum_le_sum hh
    _ = ∑ a ∈ u, ∑ b ∈ t, c a b := sum_comm
    _ ≤ ∑ _a ∈ u, (1 : ℝ) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨has, hp, _⟩ := (mem_pick r s w).mp (mem_inter.mp ha).2
      exact (sum_le_sum_of_subset_of_nonneg hts fun b _ _ => hc a b).trans
        (charge_le_one r s w hr hw has hp)
    _ = ((t ∩ pick r s w).card : ℝ) := by simp [u]

end Quadratic

end
