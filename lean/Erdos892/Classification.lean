module

public import Erdos892.Exact
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Erdős 892, the two classification questions

Indices start at zero. A quota of i + 1 corresponds to the value of
the sequence at index i. All inequalities are simultaneous.
-/

open Finset

namespace PrimitiveGrowth

def IsPrimitiveSeq (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (∀ i, 0 < a i) ∧ ∀ i j, i ≠ j → ¬a i ∣ a j

/-- Domination in the original sense with a positive real constant. -/
def HasMajorant (b : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ ∃ C : ℝ, 0 < C ∧ ∀ i, (a i : ℝ) ≤ C * (b i : ℝ)

/-- Version with a strict inequality and a natural number constant. -/
def HasPrimitiveBelow (b : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ ∃ C : ℕ, ∀ i, a i < C * b i

/-- This condition only uses b, a natural number scale, and finite systems
of real quadratic inequalities. -/
def GrowthTest (b : ℕ → ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ Test (fun i => D * b i) (fun i => (i : ℝ) + 1)

/-- The density bound uses inclusive cutoffs. -/
def DenseAt (X : ℕ → ℕ) : Prop :=
  ∃ A : Set ℕ, Primitive A ∧ ∃ c : ℝ, 0 < c ∧
    ∀ i, c * (X i : ℝ) < ((trunc A (X i)).card : ℝ)

def DensityTest (X : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Test X (fun i => c * (X i : ℝ))

def dyadic (n : ℕ → ℕ) (i : ℕ) : ℕ := 2 ^ n i

theorem dyadic_mono {n : ℕ → ℕ} (hn : Monotone n) : Monotone (dyadic n) := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide) (hn hij)

theorem dyadic_pos (n : ℕ → ℕ) (i : ℕ) : 0 < dyadic n i :=
  pow_pos (by decide) _

theorem primitive_range {a : ℕ → ℕ} (ha : IsPrimitiveSeq a) : Primitive (Set.range a) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact ha.2.1 i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg a (by_contra fun hne => ha.2.2 i j hne h)

theorem trunc_range_lower {a : ℕ → ℕ} (ha : IsPrimitiveSeq a)
    {x i : ℕ} (hi : a i ≤ x) : i + 1 ≤ (trunc (Set.range a) x).card := by
  have hh : (range (i + 1)).image a ⊆ trunc (Set.range a) x := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact mem_trunc.mpr ⟨⟨ha.2.1 j,
      (ha.1.monotone (Nat.lt_succ_iff.mp (mem_range.mp hj))).trans hi⟩, j, rfl⟩
  simpa only [card_image_of_injective _ ha.1.injective, card_range] using card_le_card hh

/-- All simultaneous integer lower quotas give a genuine increasing sequence. -/
theorem sequence_of_lower {A : Set ℕ} (hA : Primitive A) {X : ℕ → ℕ}
    (h : ∀ i, i + 1 ≤ (trunc A (X i)).card) :
    ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ ∀ i, a i ≤ X i := by
  classical
  have hinf : A.Infinite := by
    intro hf
    have hsub : trunc A (X hf.toFinset.card) ⊆ hf.toFinset :=
      fun _ hm => hf.mem_toFinset.mpr (mem_trunc.mp hm).2
    exact (Nat.not_succ_le_self _) ((h _).trans (card_le_card hsub))
  let p := fun n : ℕ => n ∈ A
  have hp : (Set.ofPred p).Infinite := hinf
  have hm : StrictMono (Nat.nth p) := Nat.nth_strictMono hp
  have hm' (i : ℕ) : Nat.nth p i ∈ A := Nat.nth_mem_of_infinite hp i
  refine ⟨Nat.nth p, ⟨hm, fun i => hA.1 _ (hm' i),
    fun i j hne hd => hne (hm.injective (hA.2 _ (hm' i) _ (hm' j) hd))⟩, ?_⟩
  intro i
  have hsub : trunc A (X i) ⊆ (range (X i + 1)).filter p :=
    fun _ hy => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_trunc.mp hy).1.2),
      (mem_trunc.mp hy).2⟩
  apply Nat.lt_succ_iff.mp
  apply Nat.nth_lt_of_lt_count
  rw [Nat.count_eq_card_filter_range]
  exact (h i).trans (card_le_card hsub)

theorem growth_iff_nat {b : ℕ → ℕ} :
    HasMajorant b ↔ ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧
      ∃ D : ℕ, 0 < D ∧ ∀ i, a i ≤ D * b i := by
  constructor
  · rintro ⟨a, ha, C, hc, hb⟩
    obtain ⟨D, hD⟩ := exists_nat_gt C
    have hd : (0 : ℝ) < D := hc.trans hD
    refine ⟨a, ha, D, by exact_mod_cast hd, fun i => ?_⟩
    have hi := (hb i).trans (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (b i)))
    exact_mod_cast hi
  · rintro ⟨a, ha, D, hd, hb⟩
    exact ⟨a, ha, D, by exact_mod_cast hd, fun i => by exact_mod_cast hb i⟩

theorem strict_iff {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) :
    HasPrimitiveBelow b ↔ HasMajorant b := by
  rw [growth_iff_nat]
  constructor
  · rintro ⟨a, ha, D, h⟩
    refine ⟨a, ha, D + 1, Nat.succ_pos _, fun i => ?_⟩
    exact (h i).le.trans (Nat.mul_le_mul_right _ (Nat.le_succ D))
  · rintro ⟨a, ha, D, _, h⟩
    refine ⟨a, ha, D + 1, fun i => (h i).trans_lt ?_⟩
    rw [Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (hb i)

/-- Necessary and sufficient conditions for a primitive majorant. -/
theorem growth_iff {b : ℕ → ℕ} (hb : Monotone b) :
    HasMajorant b ↔ GrowthTest b := by
  rw [growth_iff_nat]
  constructor
  · rintro ⟨a, ha, D, hd, h⟩
    refine ⟨D, hd, meets_test ⟨Set.range a, primitive_range ha, fun i => ?_⟩⟩
    change (i : ℝ) + 1 ≤ ((trunc (Set.range a) (D * b i)).card : ℝ)
    exact_mod_cast trunc_range_lower ha (h i)
  · rintro ⟨D, hd, h⟩
    obtain ⟨A, hA, hq⟩ := test_meets (fun _ _ h' => Nat.mul_le_mul_left D (hb h')) h
    have hq' (i : ℕ) : i + 1 ≤ (trunc A (D * b i)).card := by
      have hi : (i : ℝ) + 1 ≤ ((trunc A (D * b i)).card : ℝ) := hq i
      exact_mod_cast hi
    obtain ⟨a, ha, ha'⟩ := sequence_of_lower hA hq'
    exact ⟨a, ha, D, hd, ha'⟩

/-- Necessary and sufficient conditions for positive density on a sequence
of (not necessarily dyadic) positive integer cutoffs. -/
theorem density_iff {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 0 < X i) :
    DenseAt X ↔ DensityTest X := by
  constructor
  · rintro ⟨A, hA, c, hc, h⟩
    exact ⟨c, hc, meets_test ⟨A, hA, fun i => (h i).le⟩⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨A, hA, ha⟩ := test_meets hm h
    refine ⟨A, hA, c / 2, half_pos hc, fun i => ?_⟩
    have hx : (0 : ℝ) < X i := by exact_mod_cast hp i
    exact (mul_lt_mul_of_pos_right (half_lt_self hc) hx).trans_le (ha i)

/-- The original growth question in the strict convention. -/
theorem erdos_892_i (b : ℕ → ℕ) (hb : StrictMono b) (hpos : ∀ i, 0 < b i) :
    HasPrimitiveBelow b ↔ GrowthTest b :=
  (strict_iff hpos).trans (growth_iff hb.monotone)

/-- The prescribed dyadic density question. Also valid when an exponent is zero. -/
theorem erdos_892_iii (n : ℕ → ℕ) (hn : StrictMono n) :
    DenseAt (dyadic n) ↔ DensityTest (dyadic n) :=
  density_iff (dyadic_mono hn.monotone) (dyadic_pos n)

end PrimitiveGrowth

end
