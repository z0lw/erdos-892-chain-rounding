module

public import Erdos892.PrimeStretch
public import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root budget and geometric decay of the cost of a positive row
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

/-- The denominator is prescribed at each target, independently of its predecessor. -/
structure Schedule (D : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < n → 0 < D n
  mono : Monotone D

/-- A strict bound on the root row, stated using the sum over all primes. -/
def Fits (D : ℕ → ℕ) : Prop :=
  ∃ r : ℝ, r < 1 ∧ HasSum (fun p : Nat.Primes => 1/(D p:ℝ)) r

noncomputable def cost (D : ℕ → ℕ) (a i : ℕ) : ℝ :=
  1/(D (a * primeAt i):ℝ)

noncomputable def fee (D : ℕ → ℕ) (a : ℕ) : ℝ := ∑' i, cost D a i

variable {a b i j : ℕ} {D : ℕ → ℕ} {r : ℝ}

theorem primes_reindex (f : ℕ → ℝ) :
    HasSum (fun i => f (primeAt i)) r ↔ HasSum (fun p : Nat.Primes => f p) r := by
  let e : ℕ → Nat.Primes := fun i => ⟨primeAt i,primeAt_prime i⟩
  have hi : Function.Injective e := fun _ _ h =>
    primeAt_strict.injective (congrArg Subtype.val h)
  refine hi.hasSum_iff (f := fun p : Nat.Primes => f p) (fun x hx => False.elim (hx ?_))
  obtain ⟨k,hk⟩ := primeAt_range x.2
  exact ⟨k,Subtype.ext hk⟩

theorem root_sum_iff :
    HasSum (cost D 1) r ↔ HasSum (fun p : Nat.Primes => 1/(D p:ℝ)) r := by
  unfold cost
  simpa only [one_mul] using (primes_reindex (r := r) (fun p => 1/(D p:ℝ)))

theorem cost_nonneg (D : ℕ → ℕ) (a i : ℕ) : 0 ≤ cost D a i := by
  unfold cost
  positivity

theorem fee_nonneg (D : ℕ → ℕ) (a : ℕ) : 0 ≤ fee D a :=
  tsum_nonneg (cost_nonneg D a)

theorem Schedule.cost_le (h : Schedule D) (ha : 0 < a)
    (hab : a * primeAt i ≤ b * primeAt j) : cost D b j ≤ cost D a i := by
  have hd := h.pos _ (Nat.mul_pos ha (primeAt_prime i).pos)
  exact one_div_le_one_div_of_le (by exact_mod_cast hd) (Nat.cast_le.mpr (h.mono hab))

theorem Fits.row (hf : Fits D) (h : Schedule D) (ha : 0 < a) :
    HasSum (cost D a) (fee D a) := by
  obtain ⟨r,_,hr⟩ := hf
  refine ((root_sum_iff.mpr hr).summable.of_nonneg_of_le (cost_nonneg _ _) fun i => ?_).hasSum
  exact h.cost_le Nat.one_pos (Nat.mul_le_mul_right _ ha)

theorem Fits.anti (hf : Fits D) (h : Schedule D) (ha : 0 < a) (hab : a ≤ b) :
    fee D b ≤ fee D a :=
  (hf.row h (ha.trans_le hab)).summable.tsum_le_tsum
    (fun _ => h.cost_le ha (Nat.mul_le_mul_right _ hab)) (hf.row h ha).summable

theorem Fits.lt_one (hf : Fits D) (h : Schedule D) (ha : 0 < a) : fee D a < 1 := by
  have le := hf.anti h Nat.one_pos ha
  obtain ⟨r,hr,hs⟩ := hf
  exact le.trans_lt ((root_sum_iff.mpr hs).tsum_eq.trans_lt hr)

theorem pair_halves (h : Schedule D) (hf : Fits D) {m : ℕ}
    (hm : ∀ i, primeAt (2*i+1) ≤ 2^m * primeAt i) (ha : 0 < a) :
    2 * fee D (2^m*a) ≤ fee D a := by
  have hh := (hf.row h ha).summable
  have he : Summable (fun i => cost D a (2*i)) :=
    hh.comp_injective (i := fun i => 2*i) (by intro i j hij; dsimp only at hij; omega)
  have ho : Summable (fun i => cost D a (2*i+1)) :=
    hh.comp_injective (i := fun i => 2*i+1) (by intro i j hij; dsimp only at hij; omega)
  have hs := (he.hasSum.even_add_odd (f := cost D a) ho.hasSum).unique (hf.row h ha)
  have ht := (he.hasSum.add ho.hasSum)
  rw [hs] at ht
  have hl := (hf.row h (Nat.mul_pos (pow_pos (by decide : (0:ℕ) < 2) m) ha)).mul_left 2
  rw [← hl.tsum_eq, ← ht.tsum_eq]
  refine hl.summable.tsum_le_tsum (fun i => ?_) ht.summable
  have hi : a * primeAt (2*i+1) ≤ (2^m*a) * primeAt i := by
    rw [mul_comm (2^m),mul_assoc]
    exact Nat.mul_le_mul_left _ (hm i)
  rw [two_mul]
  exact add_le_add (h.cost_le ha ((Nat.mul_le_mul_left a
    (primeAt_strict.monotone (Nat.le_succ (2*i)))).trans hi)) (h.cost_le ha hi)

/-- Along every possible prime walk the cost halves within a fixed number of steps. -/
theorem halves (h : Schedule D) (hf : Fits D) :
    ∃ m : ℕ, ∀ a, 0 < a → 2 * fee D (2^m*a) ≤ fee D a := by
  obtain ⟨m,hm⟩ := prime_pair
  exact ⟨m,fun _ ha => pair_halves h hf hm ha⟩

end PrimitiveGrowth.Flow.Caps

end
