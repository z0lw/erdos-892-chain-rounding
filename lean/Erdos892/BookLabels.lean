module

public import Erdos892.LabelArrays
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attaching a prime square identifies the scale, bin and number of prime factors
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

theorem above_coprime {n B : ℕ} {u : Word} (hp : 0 < n)
    (hs : Smooth B n) (hu : Above B u) : Nat.Coprime n (weight u) := by
  apply Nat.coprime_of_dvd'
  intro p hph hd hd'
  have hb := hs p (Nat.mem_primeFactors.mpr ⟨hph,hd,hp.ne'⟩)
  have hm := Nat.mem_primeFactors.mpr ⟨hph,hd',hu.1.pos.ne'⟩
  rw [hu.1.factors] at hm
  obtain ⟨d,hmem,rfl⟩ := mem_image.mp hm
  rw [hu.1.height_eq hmem] at hb
  exact (not_lt_of_ge (hu.2 d hmem) hb).elim

theorem same_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hd : a ∣ b) (he : a.primeFactors.card = b.primeFactors.card) : a = b := by
  have hf := eq_of_subset_of_card_le (Nat.primeFactors_mono hd hb.ne_zero) he.ge
  exact (Nat.prod_primeFactors_of_squarefree ha).symm.trans
    ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) hf).trans (Nat.prod_primeFactors_of_squarefree hb))

namespace Window

variable {w w' : Window} {r r' : Ticket} {m : Mark} {u : Word}

theorem pick_info (hr : r ∈ w.tickets) :
    (w.Y/16 < w.pick r ∧ w.pick r ≤ w.Y) ∧ Squarefree (w.pick r) ∧
      Smooth w.B (w.pick r) ∧ (w.pick r).primeFactors.card ≤ limit w.k :=
  (w.mem_stock).mp (pick_mem hr)

theorem pick_pos (hr : r ∈ w.tickets) : 0 < w.pick r := Nat.zero_le _ |>.trans_lt (pick_info hr).1.1

theorem separated (hr : r ∈ w.tickets) (hr' : r' ∈ w'.tickets) (hs : w.scale < w'.scale) :
    w.pick r < w'.pick r' := by
  have h : w.Y ≤ w'.Y / 16 := by
    rw [Nat.le_div_iff_mul_le (by decide),Y,Y,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hs
  exact ((pick_info hr).1.2.trans h).trans_lt (pick_info hr').1.1

theorem equal_window (hr : r ∈ w.tickets) (hr' : r' ∈ w'.tickets)
    (hk : w.k = w'.k) (hq : w.q = w'.q) (he : w.pick r = w'.pick r') : w = w' := by
  have hs : w.scale = w'.scale := le_antisymm
    (le_of_not_gt fun h => (separated hr' hr h).ne he.symm)
    (le_of_not_gt fun h => (separated hr hr' h).ne he)
  have hv : w.v = w'.v := by rw [← w.scale_eq,← w'.scale_eq,hs,hk]
  cases w
  cases w'
  congr

noncomputable def key (w : Window) (r : Ticket) :=
  (w.q,(w.pick r).primeFactors.card)

theorem key_mem (hr : r ∈ w.tickets) : w.key r ∈ keys w.k := by
  have h0 : 0 < w.k := (by decide : 0 < 64).trans_le w.late
  exact mem_product.mpr ⟨mem_range.mpr (w.high.trans_le (Nat.le_mul_of_pos_right _ h0)),
    mem_range.mpr (Nat.lt_succ_of_le (pick_info hr).2.2.2)⟩

noncomputable def tag (w : Window) (m : Mark) (r : Ticket) := m w.k (w.key r)

theorem tag_prime (hm : Markers m) (hr : r ∈ w.tickets) : (w.tag m r).Prime :=
  hm.prime _ w.late _ (key_mem hr)

theorem tag_bound (hm : Markers m) (hr : r ∈ w.tickets) :
    w.tag m r ≤ 16^(w.k+1) := hm.small _ w.late _ (key_mem hr)

noncomputable def book (w : Window) (m : Mark) : Book :=
  ⟨w.B,w.heads,w.copies,fun r => (w.tag m r)^2 * w.pick r⟩

theorem residual (hr : r ∈ w.tickets) (hu : Above w.B u) :
    Squarefree (w.pick r * weight u) := by
  have h := pick_info hr
  exact (Nat.squarefree_mul (above_coprime (pick_pos hr) h.2.2.1 hu)).mpr ⟨h.2.1,hu.1.sq⟩

theorem book_valid (hm : Markers m) {D : ℕ} (hd : 0 < D) (hD : D+4 ≤ w.k) :
    (w.book m).Valid D := by
  have hsize (r : Ticket) (hr : r ∈ w.tickets) :
      2*D*(w.book m).label r ≤ 16^w.v := by
    change 2*D*((w.tag m r)^2 * w.pick r) ≤ _
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (tag_bound hm hr) 2))
      (pick_info hr).1.2).trans (w.label_small hD)
  refine ⟨w.base_large,fun _ h => head_pos (w := w) h,Nat.succ_pos _,
    w.ticket_count.1,?_,fun r hr _ h => (hsize r hr).trans (head_low (w := w) h)⟩
  intro r hr
  have he := hsize r hr
  exact ⟨Nat.mul_pos (Nat.pow_pos (tag_prime hm (w := w) hr).pos) (pick_pos (w := w) hr),
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hd)).trans
      (he.trans (Nat.pow_le_pow_right (by decide) w.v_le))⟩

end Window

end PrimitiveGrowth.Blocks

end
