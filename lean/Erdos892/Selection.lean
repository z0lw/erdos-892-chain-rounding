module

public import Erdos892.Book
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility forces the same labels and an extension of the word

The real threshold decreases under extension. The strict upper edge
of the accepted interval rules out every proper inclusion.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

abbrev Block := Book × Profile

def Ready (L : Set Book) (g : Block) : Prop :=
  g.1 ∈ L ∧ g.1.heads.Nonempty ∧ Admissible g.1.base g.2

def Safe (L : Set Book) : Prop :=
  ∀ b ∈ L, ∀ c ∈ L, ∀ p q : Slot, p.2 ∈ b.tickets → q.2 ∈ c.tickets →
    Above b.base p.1 → Above c.base q.1 → b.target p ∣ c.target q →
      b = c ∧ p.2 = q.2 ∧ p.1 ⊆ q.1

def Sound (D : ℕ) (L : Set Book) : Prop :=
  (∀ b ∈ L, b.Valid D) ∧ Safe L

def selected (L : Set Book) (f z : ℕ → ℝ) :=
  {n | ∃ g, Ready L g ∧ ∃ p ∈ g.1.slots g.2,
    g.1.Chosen f z g.2 p ∧ g.1.target p = n}

variable {D : ℕ} {L : Set Book} {b c : Book} {s t : Profile} {p q : Slot}
  {f z : ℕ → ℝ} {g g' : Block}

theorem Safe.recover (h : Safe L) (hg : Ready L g) (hg' : Ready L g')
    (hp : p ∈ g.1.slots g.2) (hq : q ∈ g'.1.slots g'.2)
    (he : g.1.target p = g'.1.target q) : g = g' ∧ p = q := by
  obtain ⟨hu,hr⟩ := mem_product.mp hp
  obtain ⟨hv,hr'⟩ := mem_product.mp hq
  have ha := Book.above hg.2.2 hu
  have ha' := Book.above hg'.2.2 hv
  obtain ⟨hb,ht,hsub⟩ := h _ hg.1 _ hg'.1 p q hr hr' ha ha' (dvd_of_eq he)
  have hsub' := (h _ hg'.1 _ hg.1 q p hr' hr ha' ha (dvd_of_eq he.symm)).2.2
  have hw := Subset.antisymm hsub hsub'
  have hs := (mem_words.mp hu).2
  rw [hw,(mem_words.mp hv).2] at hs
  exact ⟨Prod.ext hb hs.symm,Prod.ext hw ht⟩

theorem Safe.injective (h : Safe L) (hg : Ready L g) :
    Set.InjOn g.1.target (g.1.slots g.2 : Set Slot) :=
  fun _ hp _ hq he => (h.recover hg hg hp hq he).2

theorem Safe.separate (h : Safe L) (hg : Ready L g) (hg' : Ready L g')
    {n : ℕ} (hn : n ∈ g.1.output g.2) (hn' : n ∈ g'.1.output g'.2) : g = g' := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨q,hq,he⟩ := mem_image.mp hn'
  exact (h.recover hg hg' hp hq he.symm).1

theorem Book.Valid.unique_chosen (hb : b.Valid D) (hf : PeakLP.Plan f z)
    (hp : p ∈ b.slots s) (hq : q ∈ b.slots t)
    (hc : b.Chosen f z s p) (hc' : b.Chosen f z t q)
    (he : p.2 = q.2) (hsub : p.1 ⊆ q.1) : p = q := by
  have hu := (mem_product.mp hp).1
  have hv := (mem_product.mp hq).1
  by_cases h : s = t
  · subst t
    exact Prod.ext (words_same hu hv hsub) he
  have ht : s ⊂ t := by
    have hm : domain p.1 ⊆ domain q.1 := domain_mono hsub
    rw [(mem_words.mp hu).2,(mem_words.mp hv).2] at hm
    exact ⟨hm,fun h' => h (Subset.antisymm hm h')⟩
  have hp' := hc.2
  rw [he] at hp'
  exfalso
  linarith [hc'.1,hb.step hf ht,phase_anti b.base q.2.2 hsub]

theorem Sound.primitive (h : Sound D L) (hf : PeakLP.Plan f z) :
    Primitive (selected L f z) := by
  constructor
  · rintro _ ⟨g,hg,p,hp,_,rfl⟩
    exact (h.1 _ hg.1).target_pos hp
  · rintro _ ⟨⟨b,s⟩,hg,p,hp,hc,rfl⟩ _ ⟨⟨c,t⟩,hg',q,hq,hc',rfl⟩ hd
    obtain ⟨he,hr,hs⟩ := h.2 b hg.1 c hg'.1 p q (mem_product.mp hp).2
      (mem_product.mp hq).2 (Book.above hg.2.2 (mem_product.mp hp).1)
      (Book.above hg'.2.2 (mem_product.mp hq).1) hd
    subst c
    exact congrArg b.target ((h.1 b hg.1).unique_chosen hf hp hq hc hc' hr hs)

end PrimitiveGrowth.Blocks

end
