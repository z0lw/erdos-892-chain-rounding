module

public import Erdos892.Exact
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Elementary facts about square labels

These two lemmas are common to the quadratic proof and the independent
linear criterion for density. They require no prime assignment theorem.
-/

@[expose] public section

namespace PrimitiveGrowth

/-- Recover divisibility of the square labels when the target residual
factor is squarefree. -/
theorem square_label {i j a b : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hb : Squarefree b) (hd : i ^ 2 * a ∣ j ^ 2 * b) : i ∣ j := by
  have h : i ^ 2 ∣ j ^ 2 * b := (dvd_mul_right _ _).trans hd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hi.ne')
    (mul_ne_zero (pow_ne_zero 2 hj.ne') hb.ne_zero)).mpr h
  rw [Nat.factorization_mul (pow_ne_zero 2 hj.ne') hb.ne_zero,
    Nat.factorization_pow, Nat.factorization_pow] at hle
  apply (Nat.factorization_le_iff_dvd hi.ne' hj.ne').mp
  intro p
  have h1 := hle p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 := hb.natFactorization_le_one p
  omega

theorem interval_labels (m : ℕ) :
    Primitive {j : ℕ | m < j ∧ j ≤ 2 * m} := by
  constructor
  · exact fun j hj => (Nat.zero_le m).trans_lt hj.1
  · intro i hi j hj hdiv
    exact (Nat.eq_of_dvd_of_lt_two_mul ((Nat.zero_le m).trans_lt hj.1).ne' hdiv
      (hj.2.trans_lt (Nat.mul_lt_mul_of_pos_left hi.1 (by decide)))).symm

end PrimitiveGrowth

end
