module

public import Erdos892.PrimeProportion
public import Erdos892.CapCosts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing groups of consecutive prime steps
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

variable {D W : ℕ → ℕ}

theorem group_indices :
    ∃ k : ℕ, 0 < k ∧ ∀ i j : ℕ,
      primeAt ((k+1)*i+j+1) ≤ 2 * primeAt (k*i+j) := by
  obtain ⟨k,hk,h⟩ := prime_proportion
  refine ⟨k,hk,fun i j => ?_⟩
  let p := primeAt (k*i+j)
  have hp : 0 < p := (primeAt_prime _).pos
  have pc : p.primeCounting = k*i+j+1 := by
    rw [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,
      ite_eq_left (show Nat.Prime p from primeAt_prime _)]
    exact congrArg (· + 1) (Nat.primeCounting'_nth_eq _)
  have gi : i < gap p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
    exact lt_of_lt_of_le (by omega : k*i < p.primeCounting) (h p hp)
  have hi : (k+1)*i+j+1 < (2*p).primeCounting := by
    rw [add_mul,one_mul]
    unfold gap at gi
    omega
  by_contra! he
  have hh := Nat.monotone_primeCounting' (show 2*p+1 ≤ primeAt ((k+1)*i+j+1) from he)
  rw [primeAt,Nat.primeCounting'_nth_eq] at hh
  exact hi.not_ge hh

theorem block_sum {k i : ℕ} (X Y : ℕ → ℝ)
    (h : ∀ j < k, X (k*i+j) ≤ Y ((k+1)*i+j) ∧ X (k*i+j) ≤ Y ((k+1)*i+j+1)) :
    ((k:ℝ)+1) * (∑ j ∈ range k, X (k*i+j)) ≤
      (k:ℝ) * ∑ j ∈ range (k+1), Y ((k+1)*i+j) := by
  have hp (l : ℕ) (hl : l ≤ k) :
      ((k:ℝ)+1) * (∑ j ∈ range l, X (k*i+j)) ≤
        (k:ℝ) * (∑ j ∈ range l, Y ((k+1)*i+j)) + (l:ℝ) * Y ((k+1)*i+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,sum_range_succ,Nat.cast_succ,← add_assoc ((k+1)*i)]
      have h1 : (l:ℝ) ≤ k := by exact_mod_cast (show l ≤ k by omega)
      obtain ⟨ha,hb⟩ := h l hl
      linarith [ih (by omega),
        mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ (l:ℝ)+1 by positivity)]
  rw [sum_range_succ (f := fun j => Y ((k+1)*i+j)),mul_add]
  exact hp k le_rfl

theorem block_partials {k : ℕ} (X Y : ℕ → ℝ)
    (h : ∀ i j : ℕ, j < k → X (k*i+j) ≤ Y ((k+1)*i+j) ∧ X (k*i+j) ≤ Y ((k+1)*i+j+1))
    (n : ℕ) :
    ((k:ℝ)+1) * (∑ j ∈ range (k*n), X j) ≤
      (k:ℝ) * ∑ j ∈ range ((k+1)*n), Y j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,sum_range_add,sum_range_add,mul_add,mul_add]
    exact add_le_add ih (block_sum X Y (h n))

theorem grouped_fee {k : ℕ} (hk : 0 < k)
    (hi : ∀ i j : ℕ, primeAt ((k+1)*i+j+1) ≤ 2 * primeAt (k*i+j))
    (h : Schedule D) (hw : Monotone W) (hf : Budget D W) :
    ((k:ℝ)+1) * fee D W 2 ≤ (k:ℝ) * fee D W 1 := by
  have hb (i j : ℕ) (_ : j < k) :
      cost D W 2 (k*i+j) ≤ cost D W 1 ((k+1)*i+j) ∧
      cost D W 2 (k*i+j) ≤ cost D W 1 ((k+1)*i+j+1) := by
    have ha : k*i+j ≤ (k+1)*i+j := by rw [add_mul,one_mul]; omega
    have hx : 1 * primeAt ((k+1)*i+j+1) ≤ 2 * primeAt (k*i+j) := by
      simpa only [one_mul] using hi i j
    exact ⟨h.cost_le Nat.one_pos (hw (primeAt_strict.monotone ha))
      ((Nat.mul_le_mul_left 1 (primeAt_strict.monotone (Nat.le_succ _))).trans hx),
      h.cost_le Nat.one_pos (hw (primeAt_strict.monotone (ha.trans (Nat.le_succ _)))) hx⟩
  have tx (l : ℕ) (hl : 0 < l) : Filter.Tendsto (fun n : ℕ => l*n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n hl) Filter.tendsto_id
  have lx := ((hf.row h (by decide : 0 < 2)).tendsto_sum_nat.comp (tx k hk)).const_mul ((k:ℝ)+1)
  have ly := ((hf.row h Nat.one_pos).tendsto_sum_nat.comp (tx (k+1) (by omega))).const_mul (k:ℝ)
  exact le_of_tendsto_of_tendsto' lx ly (block_partials _ _ hb)

end PrimitiveGrowth.Flow.Caps

end
