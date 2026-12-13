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

/-- At step p the numerator may be forced into any one residue class modulo W p. -/
def Budget (D W : ℕ → ℕ) : Prop :=
  ∃ r : ℝ, r < 1 ∧ HasSum (fun p : Nat.Primes => (W p:ℝ)/(D p:ℝ)) r

abbrev unitWidth : ℕ → ℕ := fun _ => 1

theorem unit_schedule : Schedule unitWidth := ⟨fun _ _ => Nat.one_pos,monotone_const⟩

theorem unit_budget {D : ℕ → ℕ} : Budget D unitWidth ↔ Fits D := by
  simp only [Budget,unitWidth,Nat.cast_one,Fits]

noncomputable def cost (D W : ℕ → ℕ) (a i : ℕ) : ℝ :=
  (W (primeAt i):ℝ)/(D (a * primeAt i):ℝ)

noncomputable def fee (D W : ℕ → ℕ) (a : ℕ) : ℝ := ∑' i, cost D W a i

variable {a b i j : ℕ} {D W : ℕ → ℕ} {r : ℝ}

theorem primes_reindex (f : ℕ → ℝ) :
    HasSum (fun i => f (primeAt i)) r ↔ HasSum (fun p : Nat.Primes => f p) r := by
  let e : ℕ → Nat.Primes := fun i => ⟨primeAt i,primeAt_prime i⟩
  have hi : Function.Injective e := fun _ _ h =>
    primeAt_strict.injective (congrArg Subtype.val h)
  refine hi.hasSum_iff (f := fun p : Nat.Primes => f p) (fun x hx => False.elim (hx ?_))
  obtain ⟨k,hk⟩ := primeAt_range x.2
  exact ⟨k,Subtype.ext hk⟩

theorem root_sum_iff :
    HasSum (cost D W 1) r ↔ HasSum (fun p : Nat.Primes => (W p:ℝ)/(D p:ℝ)) r := by
  unfold cost
  simpa only [one_mul] using (primes_reindex (r := r) (fun p => (W p:ℝ)/(D p:ℝ)))

theorem cost_nonneg (D W : ℕ → ℕ) (a i : ℕ) : 0 ≤ cost D W a i := by
  unfold cost
  positivity

theorem fee_nonneg (D W : ℕ → ℕ) (a : ℕ) : 0 ≤ fee D W a :=
  tsum_nonneg (cost_nonneg D W a)

theorem Schedule.cost_le (h : Schedule D) (ha : 0 < a)
    (hij : W (primeAt j) ≤ W (primeAt i)) (hab : a * primeAt i ≤ b * primeAt j) : cost D W b j ≤ cost D W a i := by
  have hd := h.pos _ (Nat.mul_pos ha (primeAt_prime i).pos)
  exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hij) (by exact_mod_cast hd)
    (Nat.cast_le.mpr (h.mono hab))

theorem Budget.row (hf : Budget D W) (h : Schedule D) (ha : 0 < a) :
    HasSum (cost D W a) (fee D W a) := by
  obtain ⟨r,_,hr⟩ := hf
  refine ((root_sum_iff.mpr hr).summable.of_nonneg_of_le (cost_nonneg _ _ _) fun i => ?_).hasSum
  exact h.cost_le Nat.one_pos le_rfl (Nat.mul_le_mul_right _ ha)

theorem Budget.anti (hf : Budget D W) (h : Schedule D) (ha : 0 < a) (hab : a ≤ b) :
    fee D W b ≤ fee D W a :=
  (hf.row h (ha.trans_le hab)).summable.tsum_le_tsum
    (fun _ => h.cost_le ha le_rfl (Nat.mul_le_mul_right _ hab)) (hf.row h ha).summable

theorem Budget.lt_one (hf : Budget D W) (h : Schedule D) (ha : 0 < a) : fee D W a < 1 := by
  have le := hf.anti h Nat.one_pos ha
  obtain ⟨r,hr,hs⟩ := hf
  exact le.trans_lt ((root_sum_iff.mpr hs).tsum_eq.trans_lt hr)

theorem pair_halves (h : Schedule D) (hw : Monotone W) (hf : Budget D W) {m : ℕ}
    (hm : ∀ i, primeAt (2*i+1) ≤ 2^m * primeAt i) (ha : 0 < a) :
    2 * fee D W (2^m*a) ≤ fee D W a := by
  have hh := (hf.row h ha).summable
  have he : Summable (fun i => cost D W a (2*i)) :=
    hh.comp_injective (i := fun i => 2*i) (by intro i j hij; dsimp only at hij; omega)
  have ho : Summable (fun i => cost D W a (2*i+1)) :=
    hh.comp_injective (i := fun i => 2*i+1) (by intro i j hij; dsimp only at hij; omega)
  have hs := (he.hasSum.even_add_odd (f := cost D W a) ho.hasSum).unique (hf.row h ha)
  have ht := (he.hasSum.add ho.hasSum)
  rw [hs] at ht
  have hl := (hf.row h (Nat.mul_pos (pow_pos (by decide : (0:ℕ) < 2) m) ha)).mul_left 2
  rw [← hl.tsum_eq, ← ht.tsum_eq]
  refine hl.summable.tsum_le_tsum (fun i => ?_) ht.summable
  have hi : a * primeAt (2*i+1) ≤ (2^m*a) * primeAt i := by
    rw [mul_comm (2^m),mul_assoc]
    exact Nat.mul_le_mul_left _ (hm i)
  rw [two_mul]
  have hw₁ := hw (primeAt_strict.monotone (by omega : i ≤ 2*i))
  have hw₂ := hw (primeAt_strict.monotone (by omega : i ≤ 2*i+1))
  exact add_le_add (h.cost_le ha hw₁ ((Nat.mul_le_mul_left a
    (primeAt_strict.monotone (Nat.le_succ (2*i)))).trans hi)) (h.cost_le ha hw₂ hi)

/-- Along every possible prime walk the cost halves within a fixed number of steps. -/
theorem halves (h : Schedule D) (hw : Monotone W) (hf : Budget D W) :
    ∃ m : ℕ, ∀ a, 0 < a → 2 * fee D W (2^m*a) ≤ fee D W a := by
  obtain ⟨m,hm⟩ := prime_pair
  exact ⟨m,fun _ ha => pair_halves h hw hf hm ha⟩

end PrimitiveGrowth.Flow.Caps

end
