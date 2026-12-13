module

public import Erdos892.TailProfile
public import Erdos892.RoundCriteria
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility chains and linear potentials

A potential is the maximum cumulative weight below a vertex. Both
directions only use finite chains of positive integers.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

def DivChain (s : Finset ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∀ a ∈ s, ∀ b ∈ s, a ∣ b ∨ b ∣ a

def ChainMass (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 < n → 0 ≤ f n) ∧ ∀ s, DivChain s → ∑ n ∈ s, f n ≤ 1

namespace ChainMass

noncomputable def below (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Icc 1 n).powerset.filter fun s => DivChain s ∧ ∀ a ∈ s, a ∣ n

theorem mem_below {n : ℕ} {s : Finset ℕ} : s ∈ below n ↔
    s ⊆ Icc 1 n ∧ DivChain s ∧ ∀ a ∈ s, a ∣ n := by
  classical
  rw [below,mem_filter,mem_powerset]

theorem single {n : ℕ} (hn : 0 < n) : {n} ∈ below n := by
  refine mem_below.mpr ⟨singleton_subset_iff.mpr (mem_Icc.mpr ⟨hn,le_rfl⟩),?_,?_⟩
  · simp [DivChain,hn]
  · simp

theorem append {s : Finset ℕ} {a b : ℕ} (hs : s ∈ below a)
    (hl : a < b) (hd : a ∣ b) : insert b s ∈ below b := by
  obtain ⟨hu,⟨hp,hc⟩,he⟩ := mem_below.mp hs
  have hb := Nat.zero_lt_of_lt hl
  refine mem_below.mpr ⟨insert_subset (mem_Icc.mpr ⟨hb,le_rfl⟩) ?_,⟨?_,?_⟩,?_⟩
  · intro x hx
    exact mem_Icc.mpr ⟨hp x hx,(mem_Icc.mp (hu hx)).2.trans hl.le⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact hb
    · exact hp x h
  · intro x hx y hy
    rcases mem_insert.mp hx with rfl | h <;> rcases mem_insert.mp hy with rfl | h'
    · exact Or.inl (dvd_refl _)
    · exact Or.inr ((he y h').trans hd)
    · exact Or.inl ((he x h).trans hd)
    · exact hc x h y h'
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact dvd_refl _
    · exact (he x h).trans hd

theorem potential {f : ℕ → ℝ} (hf : ChainMass f) : ∃ z, PeakLP.Plan f z := by
  classical
  have h (n : ℕ) := exists_max_image (below n) (fun s => ∑ a ∈ s, f a)
    ⟨∅,mem_below.mpr ⟨empty_subset _,by simp [DivChain]⟩⟩
  choose C hC hmax using h
  refine ⟨fun n => ∑ a ∈ C n, f a,⟨?_,?_⟩⟩
  · intro n hn
    have hm := hmax n _ (single hn)
    rw [sum_singleton] at hm
    exact ⟨hf.1 _ hn,hm,hf.2 _ (mem_below.mp (hC n)).2.1⟩
  · intro a b _ hl hd
    have hn : b ∉ C a := fun hb => hl.not_ge (mem_Icc.mp ((mem_below.mp (hC a)).1 hb)).2
    have hm := hmax b _ (append (hC a) hl hd)
    rw [sum_insert hn,add_comm] at hm
    exact hm

theorem below_max {f z : ℕ → ℝ} (h : PeakLP.Plan f z) (s : Finset ℕ)
    (hc : DivChain s) (hne : s.Nonempty) : ∑ a ∈ s, f a ≤ z (s.max' hne) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let b := s.max' hne
    have hb : b ∈ s := max'_mem _ _
    rw [← sum_erase_add s f hb]
    rcases (s.erase b).eq_empty_or_nonempty with he | ht
    · rw [he,sum_empty,zero_add]
      exact (h.box _ (hc.1 _ hb)).2.1
    · let t := s.erase b
      let a := t.max' ht
      have ha : a ∈ t := max'_mem _ _
      have has := mem_of_mem_erase ha
      have hlt : a < b := lt_of_le_of_ne (le_max' _ _ has) (mem_erase.mp ha).1
      have hd := (hc.2 a has b hb).resolve_right fun h' =>
        hlt.not_ge (Nat.le_of_dvd (hc.1 a has) h')
      have hct : DivChain t := ⟨fun _ hx => hc.1 _ (mem_of_mem_erase hx),
        fun _ hx _ hy => hc.2 _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)⟩
      exact (add_le_add_left (ih t (erase_ssubset hb) hct ht) _).trans
        (h.step _ _ (hc.1 _ has) hlt hd)

end ChainMass

theorem chain_iff (f : ℕ → ℝ) : ChainMass f ↔ ∃ z, PeakLP.Plan f z := by
  refine ⟨ChainMass.potential,?_⟩
  rintro ⟨z,h⟩
  refine ⟨fun _ hn => h.nonneg hn,fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact (ChainMass.below_max h s hs hn).trans (h.box _ (hs.1 _ (max'_mem s hn))).2.2

end PrimitiveGrowth

end
