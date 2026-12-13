module

public import Erdos892.GridIntervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blocks of heads and their label arrays

A book specifies a finite set of leading factors with comparable
size, and rows of new leading factors carrying the grid. The same
book is used across different tail profiles.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

open scoped BigOperators

abbrev Ticket := ℕ × ℕ
abbrev Slot := Word × Ticket

structure Book where
  base : ℕ
  heads : Finset ℕ
  copies : ℕ
  label : Ticket → ℕ

def Admissible (B : ℕ) (s : Profile) : Prop :=
  Thin s Cell.h ∧ (∀ a ∈ s, B ≤ a.h) ∧ Readable B s

def Above (B : ℕ) (u : Word) : Prop :=
  Legal u ∧ ∀ d ∈ u, B ≤ d.1.h

namespace Book

def tickets (b : Book) : Finset Ticket := range b.copies ×ˢ rows b.base

noncomputable def slots (b : Book) (s : Profile) : Finset Slot :=
  words s ×ˢ b.tickets

noncomputable def inputs (b : Book) (s : Profile) : Finset ℕ :=
  (words s ×ˢ b.heads).image fun p => p.2 * weight p.1

noncomputable def target (b : Book) (p : Slot) := b.label p.2 * weight p.1

noncomputable def output (b : Book) (s : Profile) : Finset ℕ :=
  (b.slots s).image b.target

structure Valid (b : Book) (D : ℕ) : Prop where
  late : start ≤ b.base
  positive : ∀ d ∈ b.heads, 0 < d
  nonempty : 0 < b.copies
  enough : b.heads.card ≤ b.tickets.card
  bound : ∀ r ∈ b.tickets, 0 < b.label r ∧ b.label r ≤ 16^(2*b.base)
  shrink : ∀ r ∈ b.tickets, ∀ d ∈ b.heads, 2 * D * b.label r ≤ d

noncomputable def average (b : Book) (f : ℕ → ℝ) (s : Profile) : ℝ :=
  𝔼 u ∈ words s, 𝔼 d ∈ b.heads, f (d*weight u)

def Chosen (b : Book) (f z : ℕ → ℝ) (s : Profile) (p : Slot) : Prop :=
  b.average z s - b.average f s ≤ phase b.base p.2.2 p.1 ∧
    phase b.base p.2.2 p.1 < b.average z s

variable {b : Book} {D d n : ℕ} {s t : Profile} {p q : Slot} {u v : Word}
  {f z : ℕ → ℝ}

theorem above (hs : Admissible b.base s) (hu : u ∈ words s) : Above b.base u :=
  ⟨(mem_words.mp hu).1,fun _ hd => hs.2.1 _ (cell_mem hu hd)⟩

theorem mem_inputs : n ∈ b.inputs s ↔ ∃ u ∈ words s, ∃ d ∈ b.heads, d * weight u = n := by
  simp only [inputs,mem_image,Prod.exists,mem_product]
  exact ⟨fun ⟨u,d,⟨hu,hd⟩,h⟩ => ⟨u,hu,d,hd,h⟩,
    fun ⟨u,hu,d,hd,h⟩ => ⟨u,d,⟨hu,hd⟩,h⟩⟩

theorem Valid.input_pos (h : b.Valid D) (hn : n ∈ b.inputs s) : 0 < n := by
  obtain ⟨u,hu,d,hd,rfl⟩ := mem_inputs.mp hn
  exact Nat.mul_pos (h.positive _ hd) (mem_words.mp hu).1.pos

theorem Valid.target_pos (h : b.Valid D) (hp : p ∈ b.slots s) : 0 < b.target p :=
  Nat.mul_pos (h.bound _ (mem_product.mp hp).2).1
    (mem_words.mp (mem_product.mp hp).1).1.pos

theorem Valid.reduce (h : b.Valid D) (hs : Admissible b.base s)
    (hn : n ∈ b.inputs s) (hp : p ∈ b.slots s) : b.target p * D ≤ n := by
  obtain ⟨u,hu,d,hd,rfl⟩ := mem_inputs.mp hn
  obtain ⟨hv,hr⟩ := mem_product.mp hp
  have hw := weight_close hs.1 (fun a ha => h.late.trans (hs.2.1 _ ha)) hv hu
  calc
    _ = (D * b.label p.2) * weight p.1 := by unfold target;ring
    _ ≤ (D * b.label p.2) * (2 * weight u) := Nat.mul_le_mul_left _ hw
    _ = 2 * D * b.label p.2 * weight u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (h.shrink _ hr _ hd)

theorem Valid.target_bound (h : b.Valid D) (hs : Admissible b.base s)
    (hp : p ∈ b.slots s) :
    height (b.target p) ≤ 4 * (precision b.base s + 1)^2 := by
  let P := precision b.base s
  obtain ⟨hu,hr⟩ := mem_product.mp hp
  have hw := weight_upper hs.1 hu (N := P+1) fun _ ha =>
    Nat.lt_succ_of_le (height_le_precision _ ha)
  refine height_bound ((Nat.mul_le_mul (h.bound _ hr).2 hw).trans ?_)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change 2 * b.base + 2 * (P + 1)^2 ≤ 4 * (P + 1)^2
  have : b.base ≤ P := base_le _ _
  nlinarith

theorem Valid.box (h : b.Valid D) (hf : PeakLP.Plan f z) (hne : b.heads.Nonempty) (s : Profile) :
    0 ≤ b.average f s ∧ b.average f s ≤ b.average z s ∧ b.average z s ≤ 1 := by
  have hb (u : Word) (hu : u ∈ words s) (d : ℕ) (hd : d ∈ b.heads) :=
    hf.box (d*weight u) (Nat.mul_pos (h.positive d hd) (mem_words.mp hu).1.pos)
  exact ⟨expect_nonneg fun u hu => expect_nonneg fun d hd => (hb u hu d hd).1,
    expect_le_expect fun u hu => expect_le_expect fun d hd => (hb u hu d hd).2.1,
    expect_le (words_nonempty _) fun u hu => expect_le hne fun d hd => (hb u hu d hd).2.2⟩

theorem Valid.step (h : b.Valid D) (hf : PeakLP.Plan f z) (hsub : s ⊂ t) :
    b.average z s + b.average f t ≤ b.average z t := by
  unfold average
  rw [← words_restrict hsub.1,← expect_add_distrib]
  refine expect_le_expect fun v hv => ?_
  have hu := restrict_word hsub.1 hv
  have hd := weight_dvd (restrict_subset s v)
  have hne : weight (restrictTo s v) ≠ weight v := by
    intro he
    have he' := (mem_words.mp hu).1.unique (mem_words.mp hv).1 he
    have ht := (mem_words.mp hu).2
    rw [he',(mem_words.mp hv).2] at ht
    exact hsub.2 (by rw [ht])
  have hl := lt_of_le_of_ne (Nat.le_of_dvd (mem_words.mp hv).1.pos hd) hne
  rw [← expect_add_distrib]
  refine expect_le_expect fun d hh => ?_
  exact (plan_multiple hf (h.positive d hh)).step _ _ (mem_words.mp hu).1.pos hl hd

end Book

end PrimitiveGrowth.Blocks

end
