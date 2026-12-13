module

public import Erdos892.PrimeCrowds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing to squarefree inputs with separated prime choices

Stripping proceeds through divisor-closed sets. The only threshold
which will depend on the requested contraction is the lower height
of the surviving prime factors.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def Hereditary (S : Set ℕ) := ∀ ⦃m n : ℕ⦄, n ∈ S → m ∣ n → m ∈ S

def without (S G : Set ℕ) := {n | n ∈ S ∧ ∀ d ∈ G, ¬ d ∣ n}

theorem Hereditary.without_set {S : Set ℕ} (hs : Hereditary S) (G : Set ℕ) :
    Hereditary (without S G) :=
  fun _ _ h hd => ⟨hs h.1 hd,fun d hh hdiv => h.2 d hh (hdiv.trans hd)⟩

theorem remove {S G : Set ℕ} (hs : Hereditary S) (hb : Budget G (1/8))
    (hp : ∀ d ∈ G, 1 < d) (h : Rounds (without S G)) : Rounds S := by
  refine h.strip hb hp (fun n hn _ hbad => ?_)
  have hm : ¬∀ d ∈ G, ¬ d ∣ n := fun h' => hbad ⟨hn,h'⟩
  push Not at hm
  obtain ⟨d,hd,hdiv⟩ := hm
  exact ⟨d,hd,hdiv,hs hn (Nat.div_dvd_of_dvd hdiv)⟩

noncomputable def clean : Set ℕ :=
  without (without (without {n | Squarefree n} (exceptional omitted start))
    (exceptional pairs start)) (exceptional triples start)

theorem hereditary_sq : Hereditary {n | Squarefree n} :=
  fun _ _ hn hd => Squarefree.squarefree_of_dvd hd hn

theorem hereditary_clean : Hereditary clean :=
  ((hereditary_sq.without_set _).without_set _).without_set _

theorem from_clean (h : Rounds clean) : Rounds Set.univ := by
  apply Rounds.of_squarefree
  apply remove hereditary_sq omitted_budget omitted_large
  apply remove (hereditary_sq.without_set _) pair_budget pair_large
  exact remove ((hereditary_sq.without_set _).without_set _) triple_budget triple_large h

def Late (H n : ℕ) : Prop :=
  n ∈ clean ∧ ∀ p ∈ n.primeFactors, H ≤ height p

namespace Late

variable {H n p : ℕ}

theorem sq (hn : Late H n) : Squarefree n := hn.1.1.1.1

theorem pos (hn : Late H n) : 0 < n := Nat.pos_of_ne_zero hn.sq.ne_zero

theorem descends {m : ℕ} (hn : Late H n) (hd : m ∣ n) : Late H m :=
  ⟨hereditary_clean hn.1 hd,fun p hp => hn.2 p (Nat.primeFactors_mono hd hn.pos.ne' hp)⟩

theorem letter (hn : Late H n) (hH : start ≤ H) (hp : p ∈ n.primeFactors) :
    ∃ a : Cell, ∃ i < a.size, a.letter i = p :=
  represented (Nat.mem_primeFactors.mp hp).1
    (fun ho => hn.1.1.1.2 p ⟨_,hH.trans (hn.2 _ hp),ho⟩ (Nat.mem_primeFactors.mp hp).2.1)

theorem distinct (hn : Late H n) (hH : start ≤ H) {a : Cell} {i j : ℕ}
    (hi : i < a.size) (hj : j < a.size)
    (hpi : a.letter i ∈ n.primeFactors) (hpj : a.letter j ∈ n.primeFactors) :
    a.letter i = a.letter j := by
  by_contra hne
  have hs : {a.letter i, a.letter j} ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hpi
    · rw [mem_singleton.mp hp];exact hpj
  have hdiv := (prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd n)
  rw [prod_insert (by simpa using hne),prod_singleton] at hdiv
  have hh := hH.trans (hn.2 _ hpi)
  rw [Cell.level hi] at hh
  exact hn.1.1.2 _ ⟨a.h,hh,letters_pair hi hj⟩ hdiv

theorem sparse (hn : Late H n) (hH : start ≤ H) (h : ℕ) :
    (n.primeFactors.filter fun p => height p = h).card ≤ 2 := by
  by_contra! hbad
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hbad
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  have hb (p : ℕ) (hp : p ∈ ({x,y,z} : Finset ℕ)) : p ∈ band h :=
    mem_band.mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp (hs hp)).1).1,
      (mem_filter.mp (hs hp)).2⟩
  have he : x * (y*z) ∈ triples h :=
    mem_image.mpr ⟨(x,y,z),mem_product.mpr ⟨hb x (by simp),
      mem_product.mpr ⟨hb y (by simp),hb z (by simp)⟩⟩,rfl⟩
  have hs' := hs.trans (filter_subset _ _)
  have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) hs').trans (Nat.prod_primeFactors_dvd n)
  rw [prod_insert (by simp [hxy,hxz]),prod_insert (by simp [hyz]),prod_singleton] at hd
  have hl : start ≤ h := (hH.trans (hn.2 _ (hs' (by simp : x ∈ ({x,y,z} : Finset ℕ))))).trans_eq
    (mem_band.mp (hb x (by simp))).2
  exact hn.1.2 _ ⟨h,hl,he⟩ hd

end Late

end PrimitiveGrowth.Blocks

end
