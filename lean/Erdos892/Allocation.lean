module

public import Erdos892.Ranks
public import Erdos892.Periods
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A periodic prime allocation and its contribution on a finite interval

The primes eligible for a cofactor occupy a consecutive part of a pool.
Only a map realizing that segment and the labels at the chosen slots are
needed. No assumptions on equidistribution of primes are used.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace PrimitiveGrowth.RankLabels

def slot (N : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  if i % N ∈ S then 1 else 0

theorem slot_period (N : ℕ) (S : Finset ℕ) (i : ℕ) :
    slot N S (i+N) = slot N S i := by simp [slot]

theorem slot_one (N : ℕ) (S : Finset ℕ) (i : ℕ) : slot N S i ≤ 1 := by
  unfold slot
  split <;> decide

theorem slot_count {N : ℕ} {S : Finset ℕ} (hS : S ⊆ range N) :
    hits (slot N S) 0 N = S.card := by
  have e : (range N).filter (fun i => i % N ∈ S) = S := by
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi, h⟩
      rwa [Nat.mod_eq_of_lt (mem_range.mp hi)] at h
    · intro hi
      exact ⟨hS hi, by rwa [Nat.mod_eq_of_lt (mem_range.mp (hS hi))]⟩
  simpa only [hits, slot, zero_add, sum_boole, Nat.cast_id] using congrArg card e

/-- A prime segment realizes the label on each allocated position.
    A segment may be empty. -/
def segment (L : ℕ → ℕ) (E : ℕ → Finset ℕ) (m N : ℕ) (S : Finset ℕ) : Prop :=
  ∃ (s : ℕ) (Q : ℕ → ℕ),
    Set.InjOn Q (range (E m).card : Set ℕ) ∧
    ∀ i ∈ range (E m).card, Q i ∈ E m ∧
      ((s+i) % N ∈ S → L (Q i) = Ω m + 1)

theorem segment_lower {L : ℕ → ℕ} {E : ℕ → Finset ℕ} {m N : ℕ} {S : Finset ℕ}
    (hN : 0 < N) (hS : S ⊆ range N) (h : segment L E m N S) :
    (S.card : ℝ) / N * (E m).card ≤ (marked L E m).card + (N : ℝ) := by
  obtain ⟨s,Q,hq,hQ⟩ := h
  have h₁ := (periodic_interval hN (slot_one N S) (slot_period N S) s (E m).card).1
  rw [slot_count hS] at h₁
  have h₂ : hits (slot N S) s (E m).card ≤ (marked L E m).card := by
    simp only [hits, slot, sum_boole, Nat.cast_id]
    apply card_le_card_of_injOn Q
    · intro i hi
      obtain ⟨hi, hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(hQ i hi).1, (hQ i hi).2 hs⟩
    · intro i hi j hj
      exact hq (mem_filter.mp hi).1 (mem_filter.mp hj).1
  exact sub_le_iff_le_add.mp (h₁.trans (by exact_mod_cast h₂))

/-- The full finite transfer with one period of loss per cofactor. -/
theorem periodic_transfer {L : ℕ → ℕ} {lo hi d : ℕ} {M G : Finset ℕ}
    {P E : ℕ → Finset ℕ} {w : ℕ → ℝ} {N : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hw : ∀ j, 0 ≤ w j)
    (hM : ∀ m ∈ M, 0 < m ∧ avoids L d m ∧ Ω m + 1 ≤ d)
    (hE : ∀ m ∈ M, ∀ q ∈ E m, Nat.Prime q ∧ lo < q*m ∧ q*m ≤ hi)
    (hs : ∀ m ∈ M, 0 < N m ∧ S m ⊆ range (N m) ∧
      w (Ω m + 1) ≤ ((S m).card : ℝ) / N m ∧ segment L E m (N m) (S m))
    (hG : ∀ n ∈ G, 0 < n ∧ ∀ q ∈ P n,
      Nat.Prime q ∧ q ∣ n ∧ n / q ∈ M ∧ q ∈ E (n / q)) :
    ∑ n ∈ G, w (Ω n) * (P n).card ≤
        ((between L lo hi).card : ℝ) + ∑ m ∈ M, (N m : ℝ) := by
  refine transfer hw hM hE (fun m h => ?_) hG
  obtain ⟨hn,ha,hb,hc⟩ := hs m h
  exact (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans (segment_lower hn ha hc)

end PrimitiveGrowth.RankLabels
