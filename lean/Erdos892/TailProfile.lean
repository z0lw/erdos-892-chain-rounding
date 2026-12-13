module

public import Erdos892.LastJump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every late input has a readable tail profile
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

variable {n p H D : ℕ} {w : Window} {u : Word}

theorem Late.encode (hn : Late H n) (hH : start ≤ H) {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) : ∃ u : Word, Legal u ∧ u.image value = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,⟨by simp,by simp⟩,image_empty _⟩
  | @insert r t hr ih =>
    obtain ⟨hu,hi⟩ := insert_subset_iff.mp hs
    obtain ⟨v,hv,he⟩ := ih hi
    obtain ⟨a,i,hidx,hp⟩ := hn.letter hH hu
    have hv' : v ∈ words (domain v) := mem_words.mpr ⟨hv,rfl⟩
    have ha : a ∉ domain v := by
      intro h
      obtain ⟨j,hj⟩ := digit_exists hv' h
      have hm : a.letter j ∈ t := he ▸ mem_image_of_mem value hj
      have hm' : a.letter i ∈ n.primeFactors := hp.symm ▸ hu
      have heq := hn.distinct hH hidx (hv.1 _ hj) hm' (hi hm)
      exact hr (hp ▸ (heq.symm ▸ hm : a.letter i ∈ t))
    refine ⟨_,(mem_words.mp (insert_word ha hidx hv')).1,?_⟩
    rw [image_insert,he,show value (a,i) = r from hp]

theorem Legal.levels (hu : Legal u) :
    (domain u).image Cell.h = (u.image value).image height := by
  rw [domain,image_image,image_image]
  exact image_congr fun _ h => (hu.height_eq h).symm

theorem Legal.transfer_thin (hu : Legal u) (hs : Thin (u.image value) height) :
    Thin (domain u) Cell.h := by
  intro j
  have h := hs j
  rw [filter_image,card_image_of_injOn (hu.hered (filter_subset _ _)).inj] at h
  rw [domain,filter_image,card_image_of_injOn (hu.hered (filter_subset _ _)).2]
  refine (card_le_card ?_).trans h
  intro d hd
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd,(hu.height_eq hd).trans he⟩

theorem Window.first {J : ℕ} (w : Window) (hu : J < 2*w.B) : offset J ≤ w.B := by
  have hh : height J ≤ 8*(w.k+1)+1 := by
    apply height_bound
    rw [pow_succ']
    have := w.base_high
    omega
  have := w.late
  have := w.base_long
  unfold offset
  omega

theorem Last.readable (hj : Last n p) (hu : Legal u) (he : u.image value = later n p)
    (hhi : height p < 2*w.B) : Readable w.B (domain u) := by
  have hset := hu.levels
  rw [he] at hset
  intro a ha
  have hlev : a.h ∈ (later n p).image height := hset ▸ mem_image_of_mem Cell.h ha
  obtain ⟨r,hr,hra⟩ := mem_image.mp hlev
  have hle := later_level hr
  rcases lt_or_eq_of_le hle with hl | heq
  · obtain ⟨q,hq,hlt,hoff⟩ := hj.link hr hl
    by_cases hq' : height p < height q
    · have hm : height q ∈ (domain u).image Cell.h :=
        hset.symm ▸ mem_image_of_mem height (later_mem hq hq')
      obtain ⟨b,hb,hbq⟩ := mem_image.mp hm
      refine .inr ⟨b,hb,by omega,?_⟩
      rw [← hra,hbq]
      omega
    · left
      rw [← hra]
      omega
  · left
    rw [← hra,← heq]
    exact w.first hhi

theorem Last.admissible (hj : Last n p) (hn : Late H n) (hH : start ≤ H)
    (hu : Legal u) (he : u.image value = later n p)
    (hlo : w.B ≤ height p) (hhi : height p < 2*w.B) :
    Admissible w.B (domain u) := by
  have hs : Thin n.primeFactors height := hn.sparse hH
  refine ⟨hu.transfer_thin ?_,?_,hj.readable hu he hhi⟩
  · rw [he]; exact hs.sub (later_sub n p)
  · intro a ha
    have hset := hu.levels
    rw [he] at hset
    have hlev : a.h ∈ (later n p).image height := hset ▸ mem_image_of_mem Cell.h ha
    obtain ⟨r,hr,hra⟩ := mem_image.mp hlev
    exact (hlo.trans (later_level hr)).trans_eq hra

theorem library_covers (D : ℕ) (m : Mark) : Covers (cutoff D) (library D m) := by
  intro n hn hne
  obtain ⟨p,hj⟩ := hn.last_jump hne
  obtain ⟨w,hd,hl,hu,hmem⟩ := hj.find_window hn
  obtain ⟨u,hleg,he⟩ := hn.encode (cutoff_start D) (later_sub n p)
  refine ⟨(w.book m,domain u),⟨⟨w,hd,rfl⟩,⟨_,hmem⟩,
    hj.admissible hn (cutoff_start D) hleg he hl hu⟩,Book.mem_inputs.mpr ?_⟩
  refine ⟨u,mem_words.mpr ⟨hleg,rfl⟩,_,hmem,?_⟩
  rw [hleg.factor,he]
  exact hj.split hn.sq

/-- Unconditional simultaneous rounding with the absorbable loss. -/
theorem round_all : Rounds Set.univ := by
  obtain ⟨m,hm⟩ := markers
  exact assembly fun D hd => ⟨cutoff D,library D m,library_sound hm hd,library_covers D m⟩

end PrimitiveGrowth.Blocks

end
