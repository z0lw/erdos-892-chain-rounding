module

public import Erdos892.Simultaneous
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform absolute factor for finite fractional deadlines
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

/-- Extend the finite chain polytope by zero. -/
theorem finite_chain_extend {N : ℕ} {f : ℕ → ℝ}
    (hn : ∀ n ∈ Icc 1 N, 0 ≤ f n)
    (hc : ∀ s : Finset ℕ, s ⊆ Icc 1 N →
      (∀ a ∈ s, ∀ b ∈ s, a ∣ b ∨ b ∣ a) → ∑ n ∈ s, f n ≤ 1) :
    ∃ g : ℕ → ℝ, ChainMass g ∧ ∀ X ≤ N, ∑ n ∈ Icc 1 X, f n = ∑ n ∈ Icc 1 X, g n := by
  let g (n : ℕ) := if n ∈ Icc 1 N then f n else 0
  refine ⟨g,⟨fun n _ => ?_,fun s hs => ?_⟩,fun X hx => ?_⟩
  · unfold g
    split
    · exact hn _ ‹_›
    · exact le_rfl
  · unfold g
    rw [← sum_filter]
    exact hc _ (fun _ hh => (mem_filter.mp hh).2) (fun a ha b hb =>
      hs.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
  · refine sum_congr rfl fun n hm => ?_
    obtain ⟨ha,hb⟩ := mem_Icc.mp hm
    exact (ite_eq_left (mem_Icc.mpr ⟨ha,hb.trans hx⟩)).symm

/-- The uniform rounding conjecture of the report in
martinezmarcos/open-conjectures, results/erdos892/general-astra.md, section 3.
A single absolute factor J works for every positive increasing input b and
scale C, and gives a single infinite assignment covering all prefixes.
Index l denotes the last of l+1 deadlines. -/
theorem uniform_rounding :
    ∃ J : ℕ, 0 < J ∧ ∀ (b : ℕ → ℕ) (C : ℕ), StrictMono b → (∀ i, 0 < b i) → 0 < C →
      (∀ l : ℕ, ∃ f : ℕ → ℝ,
        (∀ n ∈ Icc 1 (C*b l), 0 ≤ f n) ∧
        (∀ s : Finset ℕ, s ⊆ Icc 1 (C*b l) →
          (∀ a ∈ s, ∀ d ∈ s, a ∣ d ∨ d ∣ a) → ∑ n ∈ s, f n ≤ 1) ∧
        ∀ i ≤ l, (i:ℝ)+1 ≤ ∑ n ∈ Icc 1 (C*b i), f n) →
      ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
        (∀ i j, i ≠ j → ¬a i ∣ a j) ∧ ∀ i, a i ≤ J * C * b i := by
  obtain ⟨J,hJ,hr⟩ := round_expand 1 zero_lt_one
  refine ⟨J,hJ,fun b C hb hp hC ht => ?_⟩
  have he : Meets (fun i => J * C * b i) (fun i => (i:ℝ)+1) := by
    refine compact (fun l => ?_)
    obtain ⟨f,hn,hc,hq⟩ := ht l
    obtain ⟨g,hg,hfg⟩ := finite_chain_extend hn hc
    obtain ⟨z,hz⟩ := hg.potential
    obtain ⟨A,ha,hA⟩ := hr g z hz
    refine ⟨A,ha,fun i hi => ?_⟩
    have h := hA _ (Nat.mul_pos hC (hp i))
    rw [one_mul, ← mul_assoc] at h
    exact (hq i hi).trans ((hfg _ (Nat.mul_le_mul_left C (hb.monotone hi))).le.trans h)
  obtain ⟨A,ha,hA⟩ := he
  have hn (i : ℕ) : i+1 ≤ (trunc A (J*C*b i)).card := by
    exact_mod_cast (show (i:ℝ)+1 ≤ ((trunc A (J*C*b i)).card:ℝ) from hA i)
  obtain ⟨a,hp,hu⟩ := sequence_of_lower ha hn
  exact ⟨a,hp.1,hp.2.1,hp.2.2,hu⟩

end PrimitiveGrowth

end
