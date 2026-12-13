module

public import Erdos892.PrimeSupply
public import Erdos892.Exact
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reserved prime windows

The prime counts in PrimeSupply use the elementary inequalities of
Chebyshev in Mathlib. Here we select a small deterministic reserve.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

structure Reserve (P : ℕ → Finset ℕ) : Prop where
  window : ∀ k, ∀ p ∈ P k, 0 < k ∧ p.Prime ∧ 16^k < p ∧ p ≤ 16^(k+1)
  max : ∀ k, ((P k).card:ℝ) ≤ cap k / 8
  min : ∀ k, 32 ≤ k → cap k / 16 ≤ ((P k).card:ℝ)

theorem reserve_exists : ∃ P : ℕ → Finset ℕ, Reserve P := by
  have h : ∀ k : ℕ, ∃ S : Finset ℕ,
      (∀ p ∈ S, 0 < k ∧ p.Prime ∧ 16^k < p ∧ p ≤ 16^(k+1)) ∧
      (S.card:ℝ) ≤ cap k / 8 ∧ (32 ≤ k → cap k / 16 ≤ (S.card:ℝ)) := by
    intro k
    by_cases hk : 32 ≤ k
    · have hu := Nat.floor_le (by linarith [cap_pos k] : (0:ℝ) ≤ cap k / 8)
      have hl := Nat.lt_floor_add_one (cap k/8)
      have hcap := primes_available k hk
      have hle : ⌊cap k / 8⌋₊ ≤ ((Ioc (16^k) (16^(k+1))).filter Nat.Prime).card :=
        by exact_mod_cast hu.trans hcap
      obtain ⟨S,hS,he⟩ := exists_subset_card_eq hle
      refine ⟨S,?_,by rw [he];exact hu,fun _ => ?_⟩
      · intro p hp
        obtain ⟨hi,ha⟩ := mem_filter.mp (hS hp)
        exact ⟨by omega,ha,mem_Ioc.mp hi⟩
      · rw [he]
        have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
        linarith [cap_lb k]
    · refine ⟨∅,by simp,?_,by simp [hk]⟩
      simpa using (by linarith [cap_pos k] : (0:ℝ) ≤ cap k / 8)
  choose P hP using h
  exact ⟨P,fun k => (hP k).1,fun k => (hP k).2.1,fun k => (hP k).2.2⟩

variable {P : ℕ → Finset ℕ}

theorem Reserve.unique (h : Reserve P) {p i j : ℕ} (hi : p ∈ P i) (hj : p ∈ P j) :
    i = j := by
  obtain ⟨_,_,ha,hb⟩ := h.window i p hi
  obtain ⟨_,_,hc,hd⟩ := h.window j p hj
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 16)).mp (ha.trans_le hd)
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 16)).mp (hc.trans_le hb)
  omega

end PrimitiveGrowth.Sparse

end
