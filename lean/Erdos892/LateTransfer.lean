module

public import Erdos892.CleanInput
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite average permits arbitrarily late starting heights

The height cutoff is chosen after the horizontal contraction, but
before the plan. It changes only the vertical constant.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace PrimitiveGrowth.Blocks

open Sparse

def AtScale (S : Set ℕ) (D : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ f z : ℕ → ℝ, PeakLP.Plan f z → ∃ A : Set ℕ, Primitive A ∧
      ∀ X : ℕ, ∑ n ∈ trunc S X, f n ≤ c * (((trunc A (X/D)).card:ℝ) + loss X)

noncomputable def mean (f : ℕ → ℝ) (s : Finset ℕ) (n : ℕ) := 𝔼 a ∈ s, f (a*n)

theorem mean_plan {s : Finset ℕ} (hne : s.Nonempty) (hs : ∀ a ∈ s, 0 < a)
    {f z : ℕ → ℝ} (hf : PeakLP.Plan f z) : PeakLP.Plan (mean f s) (mean z s) := by
  constructor
  · intro n hn
    have hb (a : ℕ) (ha : a ∈ s) := hf.box (a*n) (Nat.mul_pos (hs a ha) hn)
    exact ⟨expect_nonneg (fun a ha => (hb a ha).1),
      expect_le_expect (fun a ha => (hb a ha).2.1),
      expect_le hne (fun a ha => (hb a ha).2.2)⟩
  · intro m n hm hl hd
    unfold mean
    rw [← expect_add_distrib]
    exact expect_le_expect fun a ha => (plan_multiple hf (hs _ ha)).step m n hm hl hd

theorem AtScale.inflate {S T : Set ℕ} {D : ℕ} (ht : AtScale T D)
    {s : Finset ℕ} (hne : s.Nonempty) (hs : ∀ a ∈ s, 0 < a)
    (h : ∀ n ∈ S, 0 < n → ∃ a ∈ s, ∃ m ∈ T, a*m = n) : AtScale S D := by
  obtain ⟨c,hc,ht'⟩ := ht
  have hn := card_pos.mpr hne
  refine ⟨s.card * c,by positivity,fun f z hf => ?_⟩
  obtain ⟨A,hA,hbound⟩ := ht' _ _ (mean_plan hne hs hf)
  refine ⟨A,hA,fun X => (product_mass (I := ↑s) h hf X).trans ?_⟩
  calc
    _ ≤ ∑ a ∈ s, ∑ m ∈ trunc T X, f (a*m) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show trunc (↑s : Set ℕ) X ⊆ s from fun a ha => (mem_trunc.mp ha).2)
        (fun a ha _ => sum_nonneg fun m hm => hf.nonneg
          (Nat.mul_pos (hs _ ha) (mem_trunc.mp hm).1.1)))
      refine sum_le_sum fun a ha => sum_le_sum_of_subset_of_nonneg
        (trunc_mono T (Nat.div_le_self X a)) (fun m hm _ => ?_)
      exact hf.nonneg (Nat.mul_pos (mem_trunc.mp ha).1.1 (mem_trunc.mp hm).1.1)
    _ = (s.card:ℝ) * ∑ m ∈ trunc T X, mean f s m := by
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun m _ => (card_mul_expect s fun a => f (a*m)).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound X) (Nat.cast_nonneg _)

def initial (H : ℕ) := Icc 1 (∏ p ∈ Icc (1:ℕ) (16^H), p)

theorem initial_nonempty (H : ℕ) : (initial H).Nonempty :=
  ⟨1,mem_Icc.mpr ⟨le_rfl,show (0:ℕ) < ∏ p ∈ Icc 1 (16^H), p from
    prod_pos fun _ hp => (mem_Icc.mp hp).1⟩⟩

theorem split_at (H : ℕ) (n : ℕ) (hn : n ∈ clean) (hp : 0 < n) :
    ∃ a ∈ initial H, ∃ m ∈ {n | Late H n}, a*m = n := by
  let s := n.primeFactors.filter fun p => height p < H
  let t := n.primeFactors.filter fun p => ¬height p < H
  let a := ∏ p ∈ s, p
  let m := ∏ p ∈ t, p
  have he : a*m = n :=
    (prod_filter_mul_prod_filter_not _ (fun p => height p < H) (fun p => p)).trans
      (Nat.prod_primeFactors_of_squarefree hn.1.1.1)
  have hm : m ∣ n := he ▸ dvd_mul_left _ _
  have ha : a ∈ initial H := by
    refine mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right (show 0 < a*m by rw [he]; exact hp),?_⟩
    have hs : s ⊆ Icc 1 (16^H) := by
      intro p h
      obtain ⟨h',hl⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h').pos,
        (hi p).le.trans (Nat.pow_le_pow_right (by decide) hl)⟩
    exact prod_le_prod_of_subset_of_one_le hs (fun _ h _ => (mem_Icc.mp h).1)
  refine ⟨a,ha,m,⟨hereditary_clean hn hm,?_⟩,he⟩
  have he' : m.primeFactors = t :=
    Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
  rw [he']
  exact fun _ h => Nat.le_of_not_lt (mem_filter.mp h).2

theorem from_late (h : ∀ D : ℕ, 0 < D → ∃ H, AtScale {n | Late H n} D) :
    Rounds Set.univ := by
  apply from_clean
  intro D hD
  obtain ⟨H,hH⟩ := h D hD
  exact hH.inflate (initial_nonempty H) (fun _ h' => (mem_Icc.mp h').1) (split_at H)

end PrimitiveGrowth.Blocks

end
