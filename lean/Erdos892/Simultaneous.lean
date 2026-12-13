module

public import Erdos892.ChainMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous rounding at every real cutoff

The constants precede the weights in both quantifier orders. Only
part (a) excludes the first unit interval.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

/-- Contract a prescribed horizontal scale, uniformly in the plan. -/
theorem round_contract (D : ℕ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ f z : ℕ → ℝ, PeakLP.Plan f z →
      ∃ A : Set ℕ, Primitive A ∧ ∀ X : ℕ, 2 ≤ X →
        c * ∑ n ∈ Icc 1 (D*X), f n ≤ (trunc A X).card :=
  Blocks.round_all.contract D hD

/-- Amplify the total mass, with one horizontal scale for all plans. -/
theorem round_expand (K : ℝ) (hK : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∀ f z : ℕ → ℝ, PeakLP.Plan f z →
      ∃ A : Set ℕ, Primitive A ∧ ∀ X : ℕ, 0 < X →
        K * ∑ n ∈ Icc 1 X, f n ≤ (trunc A (D*X)).card :=
  Blocks.round_all.expand K hK

/-- Theorem 1.2(a) of the first paper for real cutoffs and a real scale. -/
theorem simultaneous_contract (D : ℝ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : ℕ → ℝ, ChainMass f →
      ∃ A : Set ℕ, Primitive A ∧ ∀ x : ℝ, 2 ≤ x →
        c * ∑ n ∈ Icc 1 ⌊D*x⌋₊, f n ≤ (trunc A ⌊x⌋₊).card := by
  let M := ⌈D⌉₊ * 2
  have hm : 0 < M := Nat.mul_pos (Nat.ceil_pos.mpr hD) (by decide)
  obtain ⟨c,hc,hr⟩ := round_contract _ hm
  refine ⟨c,hc,fun f hf => ?_⟩
  obtain ⟨z,hz⟩ := hf.potential
  obtain ⟨A,ha,hA⟩ := hr f z hz
  refine ⟨A,ha,fun x hx => ?_⟩
  have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hl : ⌊D*x⌋₊ ≤ M * ⌊x⌋₊ := by
    apply Nat.floor_le_of_le
    unfold M
    push_cast
    rw [mul_assoc]
    exact mul_le_mul (Nat.le_ceil D) (by linarith [Nat.lt_floor_add_one x])
      (by linarith) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (GrowthLP.mono_sum hz hl) hc.le).trans (hA _ h2)

/-- Theorem 1.2(b), with an integer enlargement even for real cutoffs. -/
theorem simultaneous_expand (K : ℝ) (hK : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∀ f : ℕ → ℝ, ChainMass f →
      ∃ A : Set ℕ, Primitive A ∧ ∀ x : ℝ, 1 ≤ x →
        K * ∑ n ∈ Icc 1 ⌊x⌋₊, f n ≤ (trunc A ⌊D*x⌋₊).card := by
  obtain ⟨D,hD,hr⟩ := round_expand K hK
  refine ⟨D,hD,fun f hf => ?_⟩
  obtain ⟨z,hz⟩ := hf.potential
  obtain ⟨A,ha,hA⟩ := hr f z hz
  refine ⟨A,ha,fun x hx => ?_⟩
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hl : D * ⌊x⌋₊ ≤ ⌊D*x⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (Nat.cast_nonneg _)
  exact (hA _ h1).trans (Nat.cast_le.mpr (card_le_card (trunc_mono A hl)))

/-- Arbitrary quota profiles, including those with vanishing densities. -/
theorem quota_criterion (X : ℕ → ℕ) (q : ℕ → ℝ) (hm : Monotone X)
    (hp : ∀ i, 2 ≤ X i) :
    (∃ c : ℝ, 0 < c ∧ Meets X (fun i => c * q i)) ↔
      ∃ t : ℝ, 0 < t ∧ ∀ l : ℕ, ∃ f z : ℕ → ℝ, PeakLP.Feasible (X l) f z ∧
        ∀ i ≤ l, t * q i ≤ ∑ n ∈ Icc 1 (X i), f n := by
  constructor
  · rintro ⟨c,hc,A,hA,hu⟩
    obtain ⟨f,z,hf,he⟩ := PeakLP.from_set hA
    exact ⟨c,hc,fun _ => ⟨f,z,⟨fun n hn => hf.box n (mem_Icc.mp hn).1,
      fun a b ha hl _ hd => hf.step a b ha hl hd⟩,fun i _ => (hu i).trans_eq (he _).symm⟩⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨c,hc,hr⟩ := round_contract 1 Nat.one_pos
    refine ⟨c*t,mul_pos hc ht,compact ?_⟩
    intro l
    obtain ⟨f,z,hf,hq⟩ := h l
    obtain ⟨g,w,hg,he⟩ := PeakLP.extend hf
    obtain ⟨A,ha,hA⟩ := hr g w hg
    refine ⟨A,ha,fun i hi => ?_⟩
    have hle := hA _ (hp i)
    rw [one_mul,← he _ (hm hi)] at hle
    exact (mul_assoc c t (q i)).le.trans
      ((mul_le_mul_of_nonneg_left (hq i hi) hc.le).trans hle)

end PrimitiveGrowth

end
