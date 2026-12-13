module

public import Erdos892.SparseKernel
public import Erdos892.Exact
public import Mathlib.Data.Nat.Prime.Basic
import all Erdos892.PhalGemini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reserved prime windows

The only prime estimate here is the explicit elementary lower bound
of Phal and Gemini, Lemma 3.4 in their paper. It is proved in the local
port. We use only a small fraction of the available primes.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

structure Reserve (P : ℕ → Finset ℕ) : Prop where
  window : ∀ k, ∀ p ∈ P k, 0 < k ∧ p.Prime ∧ 16^k < p ∧ p ≤ 16^(k+1)
  max : ∀ k, ((P k).card:ℝ) ≤ cap k / 8
  min : ∀ k, 32 ≤ k → cap k / 16 ≤ ((P k).card:ℝ)

theorem primes_available (k : ℕ) (hk : 32 ≤ k) :
    cap k / 8 ≤ (((Ioc (16^k) (16^(k+1))).filter Nat.Prime).card:ℝ) := by
  have h0 : 1024 ≤ (16:ℕ)^k :=
    (by decide : 1024 ≤ (16:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := Erdos892.card_primes_Ioc_ge h0
  rw [← pow_succ'] at h
  push_cast at h
  have hmul : (16:ℝ) * 16 ^ k = 16 ^ (k+1) := (pow_succ' _ _).symm
  rw [hmul] at h
  refine le_trans ?_ h
  have hpos := Real.log_pos (show (1:ℝ) < 16 ^ (k+1) from
    one_lt_pow₀ (by norm_num) (by omega))
  rw [le_div_iff₀ hpos, Real.log_pow]
  push_cast
  have h1 : Real.log 16 ≤ 15 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<16 by norm_num)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (by positivity : (0:ℝ) ≤ (k:ℝ)+1)) (by linarith [cap_pos k] : 0 ≤ cap k / 8)).trans ?_
  unfold cap kernel
  field_simp
  nlinarith [show (0:ℝ) ≤ 16^k by positivity,
    mul_nonneg (show (0:ℝ) ≤ 16^k by positivity) (Nat.cast_nonneg (α := ℝ) k)]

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
