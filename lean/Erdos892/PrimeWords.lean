module

public import Erdos892.LateTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite independent choices of a prime in every occupied cell

Words are graphs of partial functions. The product and its prime
factors remember the word, including all digits.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

open scoped BigOperators

abbrev Digit := Cell × ℕ
abbrev Word := Finset Digit
abbrev Profile := Finset Cell

noncomputable def value (d : Digit) : ℕ := d.1.letter d.2

noncomputable def weight (u : Word) : ℕ := ∏ d ∈ u, value d

def domain (u : Word) : Profile := u.image Prod.fst

def Legal (u : Word) : Prop :=
  (∀ d ∈ u, d.2 < d.1.size) ∧ Set.InjOn Prod.fst (u : Set Digit)

def alphabet (s : Profile) : Word :=
  s.biUnion fun a => (range a.size).image fun i => (a,i)

noncomputable def words (s : Profile) : Finset Word := by
  classical
  exact (alphabet s).powerset.filter fun u => Legal u ∧ domain u = s

variable {s t : Profile} {a : Cell} {u v : Word} {d e : Digit} {i : ℕ}

theorem mem_words : u ∈ words s ↔ Legal u ∧ domain u = s := by
  classical
  rw [words,mem_filter,mem_powerset,and_iff_right_of_imp]
  rintro ⟨hu,rfl⟩ d hd
  exact mem_biUnion.mpr ⟨d.1,mem_image_of_mem _ hd,
    mem_image.mpr ⟨d.2,mem_range.mpr (hu.1 _ hd),rfl⟩⟩

theorem cell_mem (hu : u ∈ words s) (hd : d ∈ u) : d.1 ∈ s :=
  (mem_words.mp hu).2 ▸ (mem_image_of_mem Prod.fst hd : d.1 ∈ domain u)

theorem digit_exists (hu : u ∈ words s) (ha : a ∈ s) : ∃ i, (a,i) ∈ u := by
  rw [← (mem_words.mp hu).2] at ha
  obtain ⟨⟨b,i⟩,hi,hb⟩ := mem_image.mp ha
  change b = a at hb
  exact ⟨i,hb ▸ hi⟩

theorem Legal.hered (hu : Legal u) (hv : v ⊆ u) : Legal v :=
  ⟨fun d hd => hu.1 d (hv hd),hu.2.mono (show (v : Set Digit) ⊆ ↑u from fun _ h => hv h)⟩

theorem Legal.prime (hu : Legal u) (hd : d ∈ u) : (value d).Prime :=
  Cell.prime (hu.1 _ hd)

theorem Legal.height_eq (hu : Legal u) (hd : d ∈ u) : height (value d) = d.1.h :=
  Cell.level (hu.1 _ hd)

theorem Legal.recover (hu : Legal u) (hv : Legal v) (hd : d ∈ u) (he : e ∈ v)
    (heq : value d = value e) : d = e :=
  Prod.ext (Cell.unique (hu.1 _ hd) (hv.1 _ he) heq).1
    (Cell.unique (hu.1 _ hd) (hv.1 _ he) heq).2

theorem Legal.inj (hu : Legal u) : Set.InjOn value (u : Set Digit) :=
  fun _ hd _ he h => hu.recover hu hd he h

theorem Legal.pos (hu : Legal u) : 0 < weight u :=
  prod_pos fun _ hd => (hu.prime hd).pos

theorem Legal.factor (hu : Legal u) : weight u = ∏ p ∈ u.image value, p :=
  (prod_image (f := fun p => p) hu.inj).symm

theorem Legal.factors (hu : Legal u) : (weight u).primeFactors = u.image value := by
  rw [hu.factor]
  apply Nat.primeFactors_prod
  rintro p hp
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  exact hu.prime hd

theorem Legal.sq (hu : Legal u) : Squarefree (weight u) := by
  have hs := Nat.squarefree_prod_primeFactors (weight u)
  rw [hu.factors,← hu.factor] at hs
  exact hs

theorem Legal.subset (hu : Legal u) (hv : Legal v) (hd : weight u ∣ weight v) : u ⊆ v := by
  have hs := Nat.primeFactors_mono hd hv.pos.ne'
  rw [hu.factors,hv.factors] at hs
  intro d hd
  obtain ⟨e,he,heq⟩ := mem_image.mp (hs (mem_image_of_mem value hd))
  exact (hv.recover hu he hd heq) ▸ he

theorem Legal.unique (hu : Legal u) (hv : Legal v) (he : weight u = weight v) :
    u = v :=
  Subset.antisymm (hu.subset hv (dvd_of_eq he)) (hv.subset hu (dvd_of_eq he.symm))

theorem weight_dvd (hu : u ⊆ v) : weight u ∣ weight v :=
  prod_dvd_prod_of_subset u v value hu

theorem domain_mono : Monotone domain := image_mono Prod.fst

theorem words_same (hu : u ∈ words s) (hv : v ∈ words s) (h : u ⊆ v) : u = v := by
  refine eq_of_subset_of_card_le h ?_
  obtain ⟨hl,hs⟩ := mem_words.mp hu
  obtain ⟨hl',hs'⟩ := mem_words.mp hv
  rw [← card_image_of_injOn hl.2,← card_image_of_injOn hl'.2]
  exact le_of_eq (congrArg card (hs'.trans hs.symm))

theorem words_empty : words ∅ = {∅} := by
  ext u
  rw [mem_words,mem_singleton]
  constructor
  · intro hu
    simpa [domain] using hu.2
  · rintro rfl
    exact ⟨⟨by simp,by simp⟩,by simp [domain]⟩

theorem insert_word (ha : a ∉ s) (hi : i < a.size) (hu : u ∈ words s) :
    insert (a,i) u ∈ words (insert a s) := by
  obtain ⟨hl,hd⟩ := mem_words.mp hu
  refine mem_words.mpr ⟨⟨?_,?_⟩,by rw [domain,image_insert];exact congrArg (insert a) hd⟩
  · intro d h
    rcases mem_insert.mp h with rfl | h
    · exact hi
    · exact hl.1 _ h
  · have hn : ∀ d ∈ u, d.1 ≠ a := by
      intro d h he
      exact ha (he ▸ cell_mem hu h)
    intro x hx y hy he
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · rfl
    · exact (hn y hy he.symm).elim
    · exact (hn x hx he).elim
    · exact hl.2 hx hy he

theorem words_nonempty (s : Profile) : (words s).Nonempty := by
  induction s using Finset.induction_on with
  | empty => simp [words_empty]
  | @insert a s ha ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨_,insert_word ha a.size_pos hu⟩

def restrictTo (s : Profile) (u : Word) : Word := u.filter fun d => d.1 ∈ s

theorem restrict_subset (s : Profile) (u : Word) : restrictTo s u ⊆ u := filter_subset _ _

theorem restrict_word (h : s ⊆ t) (hu : u ∈ words t) :
    restrictTo s u ∈ words s := by
  refine mem_words.mpr ⟨(mem_words.mp hu).1.hered (restrict_subset _ _),?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hd).2
  · intro ha
    obtain ⟨i,hi⟩ := digit_exists hu (h ha)
    exact mem_image.mpr ⟨(a,i),mem_filter.mpr ⟨hi,ha⟩,rfl⟩

theorem restrict_full (hu : u ∈ words s) : restrictTo s u = u :=
  filter_true_of_mem fun _ h => cell_mem hu h

theorem restrict_more (hn : a ∉ s) (i : ℕ) :
    restrictTo s (insert (a,i) u) = restrictTo s u := by
  simp [restrictTo,filter_insert,hn]

theorem peel (hu : u ∈ words (insert a s)) (hi : (a,i) ∈ u) :
    insert (a,i) (restrictTo s u) = u := by
  refine Subset.antisymm (insert_subset hi (restrict_subset _ _)) ?_
  intro d hd
  rcases mem_insert.mp (cell_mem hu hd) with he | he
  · exact mem_insert.mpr (.inl ((mem_words.mp hu).1.2 hd hi he))
  · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hd,he⟩))

theorem words_step (ha : a ∉ s) (f : Word → ℝ) :
    (𝔼 u ∈ words (insert a s), f u) =
      𝔼 i ∈ range a.size, 𝔼 u ∈ words s, f (insert (a,i) u) := by
  rw [← expect_product']
  symm
  refine expect_nbij (fun p => insert (a,p.1) p.2)
    (fun p hp => insert_word ha (mem_range.mp (mem_product.mp hp).1) (mem_product.mp hp).2)
    (fun _ _ => rfl) ?_ ?_
  · rintro ⟨i,u⟩ hp ⟨j,v⟩ hq he
    have hu := (mem_product.mp hp).2
    have hv := (mem_product.mp hq).2
    change insert (a,i) u = insert (a,j) v at he
    have hi : (a,i) ∈ insert (a,j) v := he ▸ mem_insert_self _ _
    have hij : i = j := by
      rcases mem_insert.mp hi with heq | hm
      · exact congrArg Prod.snd heq
      · exact (ha (cell_mem hv hm)).elim
    have her := congrArg (restrictTo s) he
    rw [restrict_more ha,restrict_more ha,
      restrict_full hu,restrict_full hv] at her
    exact Prod.ext hij her
  · intro u hu
    obtain ⟨i,hi⟩ := digit_exists hu (mem_insert_self _ _)
    exact ⟨(i,restrictTo s u),
      mem_product.mpr ⟨mem_range.mpr ((mem_words.mp hu).1.1 _ hi),
        restrict_word (subset_insert _ _) hu⟩,peel hu hi⟩

/-- Every restricted profile has the uniform marginal law. -/
theorem words_restrict (hs : s ⊆ t) (f : Word → ℝ) :
    (𝔼 v ∈ words t, f (restrictTo s v)) = 𝔼 u ∈ words s, f u := by
  have aux (w : Profile) :
      (𝔼 v ∈ words (s ∪ w), f (restrictTo s v)) = 𝔼 u ∈ words s, f u := by
    induction w using Finset.induction_on with
    | empty =>
      rw [union_empty]
      exact expect_congr rfl fun v hv => congrArg f (restrict_full hv)
    | @insert a w ha ih =>
      rw [union_insert]
      by_cases has : a ∈ s
      · rw [insert_eq_of_mem (mem_union_left _ has)]
        exact ih
      · rw [words_step (by simp [ha,has])]
        simp_rw [restrict_more has]
        rw [expect_const (nonempty_range_iff.mpr a.size_pos.ne')]
        exact ih
  simpa only [union_eq_right.mpr hs] using aux t

end PrimitiveGrowth.Blocks

end
