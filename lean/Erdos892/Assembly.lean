module

public import Erdos892.BlockMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a supply of labels to simultaneous rounding

For each cutoff use only blocks that meet the cutoff. The selected
primitive set itself is independent of that cutoff.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def Covers (H : ℕ) (L : Set Book) : Prop :=
  ∀ n : ℕ, Late H n → n ≠ 1 → ∃ g, Ready L g ∧ n ∈ g.1.inputs g.2

variable {H D : ℕ} {L : Set Book} {f z : ℕ → ℝ}

theorem global_price (hD : 0 < D) (h : Sound D L) (hf : PeakLP.Plan f z)
    (X : ℕ) (s : Finset ℕ) (hx : ∀ n ∈ s, n ≤ X)
    (hc : ∀ n ∈ s, ∃ g, Ready L g ∧ n ∈ g.1.inputs g.2) :
    ∑ n ∈ s, f n ≤ ∑ m ∈ Icc 1 (X/D), price (selected L f z) m := by
  classical
  have he : ∀ n, ∃ g, n ∈ s → Ready L g ∧ n ∈ g.1.inputs g.2 := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨g,hg⟩ := hc n hn
      exact ⟨g,fun _ => hg⟩
    · exact ⟨(⟨0,∅,0,fun _ => 0⟩,∅),fun hh => (hn hh).elim⟩
  choose a ha using he
  let F := s.image a
  let U (g : Block) := g.1.output g.2
  have hr (g : Block) (hg : g ∈ F) : Ready L g := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    exact (ha n hn).1
  have hdis : (↑F : Set Block).PairwiseDisjoint U := by
    apply pairwiseDisjoint_iff.mpr
    rintro g hg g' hg' ⟨m,hm⟩
    obtain ⟨hm,hm'⟩ := mem_inter.mp hm
    exact h.2.separate (hr g hg) (hr g' hg') hm hm'
  have hsub : F.biUnion U ⊆ Icc 1 (X/D) := by
    intro m hm
    obtain ⟨g,hg,hm⟩ := mem_biUnion.mp hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    obtain ⟨hr',hi⟩ := ha n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have hb := h.1 _ hr'.1
    exact mem_Icc.mpr ⟨hb.target_pos hp,(Nat.le_div_iff_mul_le hD).mpr
      ((hb.reduce hr'.2.2 hi hp).trans (hx _ hn))⟩
  have hmap (n : ℕ) (hn : n ∈ s) : a n ∈ F := mem_image_of_mem a hn
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => price_nonneg (selected L f z) m))
  rw [← sum_fiberwise_of_maps_to hmap,sum_biUnion hdis]
  refine sum_le_sum fun g hg => ?_
  have hsmall : (s.filter fun n => a n = g) ⊆ g.1.inputs g.2 := by
    intro n hn
    obtain ⟨hn',he'⟩ := mem_filter.mp hn
    rw [← he']
    exact (ha n hn').2
  exact (sum_le_sum_of_subset_of_nonneg hsmall (fun n hn _ =>
    hf.nonneg ((h.1 _ (hr _ hg).1).input_pos hn))).trans (block_price hf h (hr g hg))

theorem dispense_one (hf : PeakLP.Plan f z) (s : Finset ℕ) :
    ∑ n ∈ s, f n ≤ 1 + ∑ n ∈ s.erase 1, f n := by
  by_cases h : 1 ∈ s
  · rw [← add_sum_erase s f h]
    exact add_le_add_left (hf.le_one Nat.one_pos) _
  · rw [erase_eq_of_notMem h]
    linarith

theorem from_books (hD : 0 < D) (h : Sound D L) (hc : Covers H L) :
    AtScale {n | Late H n} D := by
  refine ⟨16386,by norm_num,fun f z hf => ⟨selected L f z,h.primitive hf,fun X => ?_⟩⟩
  let s := trunc {n | Late H n} X
  have hu := global_price hD h hf X (s.erase 1)
    (fun _ hn => (mem_trunc.mp (mem_of_mem_erase hn)).1.2)
    (fun n hn => hc n (mem_trunc.mp (mem_of_mem_erase hn)).2 (mem_erase.mp hn).1)
  have he := hu.trans (cost_total (selected L f z) (X/D))
  refine (dispense_one hf s).trans ?_
  linarith [loss_mono (Nat.div_le_self X D),one_le_loss X,
    Nat.cast_nonneg (α := ℝ) (trunc (selected L f z) (X/D)).card]

theorem assembly (h : ∀ D : ℕ, 0 < D → ∃ H L, Sound D L ∧ Covers H L) :
    Rounds Set.univ := by
  refine from_late fun D hD => ?_
  obtain ⟨H,L,hL,hc⟩ := h D hD
  exact ⟨H,from_books hD hL hc⟩

end PrimitiveGrowth.Blocks

end
