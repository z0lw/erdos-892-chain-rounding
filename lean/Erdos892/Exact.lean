module

public import Erdos892.Quadratic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Nth

@[expose] public section

/-!
# An exact simultaneous criterion on arbitrary increasing integer cutoffs

A finite list of quadratic inequalities over a unit box is feasible precisely
when a single primitive set meets all of the quotas. Compactness is applied
to the rounded sets. No density assumption or relaxation of a quota is used.
-/

open Finset Filter

namespace PrimitiveGrowth

/-- A primitive set contains only positive integers. Its two comparable
elements must coincide. -/
def Primitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 0 < a) ∧ ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b

/-- Members of a set in the inclusive interval [1,x]. -/
noncomputable def trunc (A : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 x).filter (· ∈ A)

theorem mem_trunc {A : Set ℕ} {x a : ℕ} :
    a ∈ trunc A x ↔ (1 ≤ a ∧ a ≤ x) ∧ a ∈ A := by
  classical
  simp only [trunc, mem_filter, mem_Icc]

theorem trunc_subset {A : Set ℕ} {x : ℕ} : trunc A x ⊆ Icc 1 x :=
  fun _ ha => mem_Icc.mpr (mem_trunc.mp ha).1

theorem trunc_mono (A : Set ℕ) : Monotone (trunc A) := by
  intro x y h a ha
  obtain ⟨⟨hl, hu⟩, hm⟩ := mem_trunc.mp ha
  exact mem_trunc.mpr ⟨⟨hl, hu.trans h⟩, hm⟩

/-- At cutoff x the second index of the interaction runs up to N. -/
noncomputable def value (N : ℕ) (w : ℕ → ℝ) (x : ℕ) : ℝ :=
  Quadratic.score (· ∣ ·) (Icc 1 N) w (Icc 1 x)

/-- Existence of unit-box weights for each finite horizon. The test
only reads the entries w(1), ..., w(X l) when X is nondecreasing. -/
def Test (X : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∀ l : ℕ, ∃ w : ℕ → ℝ, (∀ n ∈ Icc 1 (X l), 0 ≤ w n ∧ w n ≤ 1) ∧
    ∀ i ≤ l, q i ≤ value (X l) w (X i)

/-- All cutoffs share the same set. -/
def Meets (X : ℕ → ℕ) (q : ℕ → ℝ) : Prop :=
  ∃ A : Set ℕ, Primitive A ∧ ∀ i, q i ≤ ((trunc A (X i)).card : ℝ)

/-- The quadratic formulation rounds without loss at each of the
N cutoffs, using the same primitive subset of [1,N]. -/
theorem round_finite {N : ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ Icc 1 N, 0 ≤ w n ∧ w n ≤ 1) :
    ∃ A : Set ℕ, Primitive A ∧ A ⊆ ↑(Icc 1 N) ∧
      ∀ x ≤ N, value N w x ≤ ((trunc A x).card : ℝ) := by
  let s := Icc 1 N
  let a := Quadratic.pick (· ∣ ·) s w
  have hs : a ⊆ s := Quadratic.pick_subset _ _ _
  refine ⟨↑a, ⟨fun n hn => (mem_Icc.mp (hs hn)).1,
    fun _ hn _ hm h => Quadratic.pick_antichain _ _ _ hn hm h⟩, hs, ?_⟩
  intro x hx
  have he : trunc (↑a) x = Icc 1 x ∩ a := by
    ext n
    simp only [mem_trunc, mem_coe, mem_inter, mem_Icc]
  rw [he]
  apply Quadratic.round (· ∣ ·) s w (fun _ _ => dvd_refl _)
    (fun _ _ _ _ _ _ => dvd_trans) id _ hw (Icc 1 x)
  · exact fun n hn => mem_Icc.mpr
      ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hx⟩
  · intro m hm n hn hmn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (Nat.le_of_dvd (mem_Icc.mp hn).1 hmn).trans (mem_Icc.mp hn).2⟩
  · intro m _ n hn hmn hne
    exact lt_of_le_of_ne (Nat.le_of_dvd (mem_Icc.mp hn).1 hmn) hne

/-- A constant weight on a primitive set, zero elsewhere. -/
noncomputable def mark (A : Set ℕ) (z : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then z else 0

theorem mark_box (A : Set ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (n : ℕ) :
    0 ≤ mark A z n ∧ mark A z n ≤ 1 := by
  classical
  by_cases h : n ∈ A <;> simp [mark, h, hz, hz']

theorem value_mark {A : Set ℕ} (hA : Primitive A) (N : ℕ) (z : ℝ) (x : ℕ) :
    value N (mark A z) x = ((trunc A x).card : ℝ) * z := by
  classical
  have ht : ∀ n, Quadratic.term (· ∣ ·) (Icc 1 N) (mark A z) n = mark A z n := by
    intro n
    by_cases hn : n ∈ A
    · have he : (∑ m ∈ Quadratic.above (· ∣ ·) (Icc 1 N) n, mark A z m) = 0 := by
        apply sum_eq_zero
        intro m hm
        obtain ⟨_, hnm, hne⟩ := mem_filter.mp hm
        have : m ∉ A := fun h => hne (hA.2 n hn m h hnm).symm
        simp [mark, this]
      rw [Quadratic.term, he, sub_zero, mul_one]
    · simp [Quadratic.term, mark, hn]
  unfold value Quadratic.score
  simp_rw [ht]
  change (∑ n ∈ Icc 1 x, if n ∈ A then z else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem meets_test {X : ℕ → ℕ} {q : ℕ → ℝ} (h : Meets X q) : Test X q := by
  obtain ⟨A, hA, ha⟩ := h
  intro l
  refine ⟨mark A 1, fun n _ => mark_box _ zero_le_one le_rfl n, ?_⟩
  intro i _
  simpa [value_mark hA] using ha i

/-- Compactness for simultaneous lower quotas. A free ultrafilter
on the horizon indices stabilizes membership on every finite interval. -/
theorem compact {X : ℕ → ℕ} {q : ℕ → ℝ}
    (h : ∀ l : ℕ, ∃ A : Set ℕ, Primitive A ∧
      ∀ i ≤ l, q i ≤ ((trunc A (X i)).card : ℝ)) : Meets X q := by
  classical
  choose A hp hb using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let B := {n | ∀ᶠ l in U, n ∈ A l}
  have hpos {n : ℕ} (hn : n ∈ B) : ∀ᶠ l in U, n ∈ A l := hn
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨l, hla⟩ := (hpos ha).exists
    exact (hp l).1 a hla
  · intro a ha b hb' hab
    obtain ⟨l, hla, hlb⟩ := ((hpos ha).and (hpos hb')).exists
    exact (hp l).2 a hla b hlb hab
  · intro i
    have hl : ∀ᶠ l in U, i ≤ l :=
      (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
    have he : ∀ᶠ l in U, ∀ n ∈ Icc 1 (X i), n ∈ A l ↔ n ∈ B := by
      rw [eventually_all_finset]
      intro n _
      by_cases hn : n ∈ B
      · exact (hpos hn).mono fun _ hna => iff_of_true hna hn
      · have hneg : ∀ᶠ l in U, n ∉ A l := Ultrafilter.eventually_not.mpr hn
        exact hneg.mono fun _ hna => iff_of_false hna hn
    obtain ⟨l, hil, hl⟩ := (hl.and he).exists
    have heq : trunc (A l) (X i) = trunc B (X i) := by
      ext n
      simp only [mem_trunc]
      exact and_congr_right fun h => hl n (mem_Icc.mpr h)
    rw [← heq]
    exact hb l i hil

theorem test_meets {X : ℕ → ℕ} {q : ℕ → ℝ} (hX : Monotone X)
    (h : Test X q) : Meets X q := by
  apply compact
  intro l
  obtain ⟨w, hw, hv⟩ := h l
  obtain ⟨A, hA, _, ha⟩ := round_finite hw
  exact ⟨A, hA, fun i hi => (hv i hi).trans (ha _ (hX hi))⟩

theorem test_iff {X : ℕ → ℕ} {q : ℕ → ℝ} (hX : Monotone X) :
    Test X q ↔ Meets X q := ⟨test_meets hX, meets_test⟩

end PrimitiveGrowth

end
