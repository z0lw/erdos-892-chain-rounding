module

public import Erdos892.MeshLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One estimate per admissible block

The full input mass is bounded by prices of all distinct output
candidates. A single input in the cutoff will suffice for charging
the entire block there.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

open scoped BigOperators

variable {D : ℕ} {L : Set Book} {b : Book} {s : Profile} {f z : ℕ → ℝ}

theorem two_mean {α : Type*} {t : Finset α} (ht : t.Nonempty) {g j : α → ℝ} {e : ℝ}
    (h : ∀ x ∈ t, 2*g x + e ≤ j x) :
    2 * (𝔼 x ∈ t, g x) + e ≤ 𝔼 x ∈ t, j x := by
  have h1 := expect_le_expect (s := t) (f := fun x => 2*g x + e) h
  rw [expect_add_distrib,expect_const ht,← mul_expect] at h1
  exact h1

theorem hit_price (hb : b.Valid D) (hr : Ready L (b,s))
    {p : Slot} (hp : p ∈ b.slots s) :
    2 * hit (b.average z s - b.average f s) (b.average z s) (phase b.base p.2.2 p.1)
      + mesh b.base s ≤ price (selected L f z) (b.target p) := by
  classical
  unfold price hit
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hb.mesh_le hr.2.2 hp)
  split
  · next h =>
      have hn : b.target p ∈ selected L f z := ⟨(b,s),hr,p,hp,h,rfl⟩
      rw [ite_eq_left hn]
  · split <;> norm_num

theorem average_price (hf : PeakLP.Plan f z) (hb : b.Valid D) (hr : Ready L (b,s)) :
    b.average f s ≤ 𝔼 p ∈ b.slots s, price (selected L f z) (b.target p) := by
  obtain ⟨_,h1,h2⟩ := hb.box hf hr.2.1 s
  have hs : Admissible b.base s := hr.2.2
  refine (hit_bound hs.2.2 hs.2.1 hs.1 h1 h2).trans ?_
  rw [Book.slots,expect_product]
  refine two_mean (words_nonempty _) fun u hu => ?_
  rw [Book.tickets,expect_product]
  have hn : (range b.copies).Nonempty := ⟨0,mem_range.mpr hb.nonempty⟩
  refine le_trans (expect_const hn _).symm.le (expect_le_expect ?_)
  intro i hi
  exact two_mean (rows_ne _) fun j hj => hit_price hb hr
    (p := (u,i,j)) (mem_product.mpr ⟨hu,mem_product.mpr ⟨hi,hj⟩⟩)

theorem input_mass (hf : PeakLP.Plan f z) (hb : b.Valid D) (s : Profile) :
    ∑ n ∈ b.inputs s, f n ≤
      ((words s ×ˢ b.heads).card:ℝ) * b.average f s := by
  rw [Book.average,← expect_product',card_mul_expect]
  exact sum_image_le_of_nonneg (g := fun p : Word × ℕ => p.2 * weight p.1)
    (fun _ hn => hf.nonneg (hb.input_pos (s := s) hn))

theorem block_price (hf : PeakLP.Plan f z) (h : Sound D L) (hr : Ready L (b,s)) :
    ∑ n ∈ b.inputs s, f n ≤ ∑ n ∈ b.output s, price (selected L f z) n := by
  have hb := h.1 b hr.1
  have hle : (words s ×ˢ b.heads).card ≤ (b.slots s).card := by
    rw [Book.slots,card_product,card_product]
    exact Nat.mul_le_mul_left _ hb.enough
  refine (input_mass hf hb s).trans ?_
  have hu := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hle) (average_price hf hb hr)
    (hb.box hf hr.2.1 s).1 (Nat.cast_nonneg _)
  rw [card_mul_expect] at hu
  rw [Book.output,sum_image (h.2.injective hr)]
  exact hu

end PrimitiveGrowth.Blocks

end
