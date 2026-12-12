module

public import Erdos892.Interior

/-!
# Two numerical tests

Both are sequences of real numbers in [0,1]. At index l we read the
first l+1 inputs, starting at zero. All table entries are strictly
between zero and one. The growth number has l+1 table entries,
one real ratio, and a choice of one integer between 1 and l+1, even for very large b.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

/-- A finite vector indexed by 1,...,h. -/
abbrev Row (h : ℕ) := ↥(Icc 1 h) → ℝ

/-- Extension by zero. -/
noncomputable def entry {h : ℕ} (v : Row h) (a : ℕ) : ℝ :=
  if ha : a ∈ Icc 1 h then v ⟨a, ha⟩ else 0

theorem entry_at {h : ℕ} (v : Row h) {a : ℕ} (ha : a ∈ Icc 1 h) :
    entry v a = v ⟨a, ha⟩ := by
  simp only [entry, dite_eq_left ha]

/-- One bounded scalar optimization. We include zero (even when the
positive part of the feasible set is empty). -/
noncomputable def level (R : ℝ → Prop) : ℝ :=
  sSup {t : ℝ | t = 0 ∨ 0 < t ∧ t ≤ 1 ∧ R t}

def Uniform (a : ℕ → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ l, c ≤ a l

def Often (a : ℕ → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ k, ∃ l ≥ k, c ≤ a l

/-- The finite growth test. The input at i is clipped at h = l + 1. -/
def GrowthTrial (b : ℕ → ℕ) (l : ℕ) (t : ℝ) : Prop :=
  ∃ d ∈ Icc 1 (l + 1), ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ t * d ≤ r ^ 2 ∧
    ∃ v : Row (l + 1), Interior (l + 1) (entry v) ∧
      ∀ i ≤ l, r * ((i : ℝ) + 1) ≤
        value (l + 1) (entry v) (min (d * b i) (l + 1))

noncomputable def growthNumber (b : ℕ → ℕ) (l : ℕ) : ℝ := level (GrowthTrial b l)

/-- Positive density at the cutoffs X i. In the application X i = 2 ^ n i. -/
def PeakTrial (X : ℕ → ℕ) (l : ℕ) (t : ℝ) : Prop :=
  ∃ v : Row (X l), Interior (X l) (entry v) ∧
    ∀ i ≤ l, t * X i ≤ value (X l) (entry v) (X i)

noncomputable def peakNumber (X : ℕ → ℕ) (l : ℕ) : ℝ := level (PeakTrial X l)

theorem level_bounded (R : ℝ → Prop) : 0 ≤ level R ∧ level R ≤ 1 := by
  let S := {t : ℝ | t = 0 ∨ 0 < t ∧ t ≤ 1 ∧ R t}
  have hz : (0 : ℝ) ∈ S := Or.inl rfl
  have hub : ∀ t ∈ S, t ≤ 1 := by
    intro t ht
    rcases ht with rfl | ⟨_, h, _⟩
    · exact zero_le_one
    · exact h
  exact ⟨le_csSup ⟨1, hub⟩ hz, csSup_le ⟨0, hz⟩ hub⟩

theorem le_level {R : ℝ → Prop} {t : ℝ} (hp : 0 < t) (hu : t ≤ 1) (h : R t) :
    t ≤ level R := by
  unfold level
  suffices hb : BddAbove {z : ℝ | z = 0 ∨ 0 < z ∧ z ≤ 1 ∧ R z} from
    le_csSup hb (Or.inr ⟨hp, hu, h⟩)
  refine ⟨1, fun z hz => ?_⟩
  rcases hz with rfl | ⟨_, h', _⟩
  · exact zero_le_one
  · exact h'

theorem trial_of_level {R : ℝ → Prop} {c : ℝ} (hp : 0 < c) (hc : c ≤ level R) :
    ∃ t : ℝ, c / 2 < t ∧ t ≤ 1 ∧ R t := by
  have hn : {z : ℝ | z = 0 ∨ 0 < z ∧ z ≤ 1 ∧ R z}.Nonempty := ⟨0, Or.inl rfl⟩
  obtain ⟨t, ht, hl⟩ := exists_lt_of_lt_csSup hn ((half_lt_self hp).trans_le hc)
  rcases ht with rfl | ⟨_, hu, h⟩
  · exact ((half_pos hp).not_ge hl.le).elim
  · exact ⟨t, hl, hu, h⟩

theorem Uniform.often {a : ℕ → ℝ} (h : Uniform a) : Often a := by
  obtain ⟨c, hc, ha⟩ := h
  exact ⟨c, hc, fun k => ⟨k, le_rfl, ha k⟩⟩

/-- The finite box can realize one fourth of every positive count of
any primitive set, using a single vector at each horizon. -/
theorem row_of_primitive {A : Set ℕ} (hA : Primitive A) {h : ℕ} (hh : 0 < h) :
    ∃ v : Row h, Interior h (entry v) ∧ ∀ x ≤ h, 0 < (trunc A x).card →
      ((trunc A x).card : ℝ) / 4 ≤ value h (entry v) x := by
  let v : Row h := fun a => shade h A a.val
  have hv (a : ℕ) (ha : a ∈ Icc 1 h) : entry v a = shade h A a := entry_at v ha
  refine ⟨v, fun a ha => ?_, ?_⟩
  · rw [hv a ha]
    exact shade_mem hh A a ha
  intro x hx hp
  apply (value_shade hh hA hx hp).trans_eq
  unfold value Quadratic.score
  apply sum_congr rfl
  intro a ha
  have ha' : a ∈ Icc 1 h := mem_Icc.mpr ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2.trans hx⟩
  unfold Quadratic.term
  rw [hv a ha']
  have hsum : (∑ b ∈ Quadratic.above (· ∣ ·) (Icc 1 h) a, entry v b) =
      ∑ b ∈ Quadratic.above (· ∣ ·) (Icc 1 h) a, shade h A b :=
    sum_congr rfl fun b hb => hv b (mem_filter.mp hb).1
  rw [hsum]

/-- Only the clipped prefix of the input matters. -/
theorem growthNumber_congr {b b' : ℕ → ℕ} {l : ℕ}
    (he : ∀ i ≤ l, min (b i) (l + 1) = min (b' i) (l + 1)) :
    growthNumber b l = growthNumber b' l := by
  have aux (i : ℕ) (hi : i ≤ l) (d : ℕ) (hd : d ∈ Icc 1 (l + 1)) :
      min (d * b i) (l + 1) = min (d * b' i) (l + 1) := by
    have h1 := he i hi
    by_cases h : b i = b' i
    · rw [h]
    have hd' := (mem_Icc.mp hd).1
    have h2 : l + 1 ≤ b i := by omega
    have h3 : l + 1 ≤ b' i := by omega
    rw [min_eq_right (h2.trans (Nat.le_mul_of_pos_left _ hd')),
      min_eq_right (h3.trans (Nat.le_mul_of_pos_left _ hd'))]
  apply congrArg level
  funext t
  apply propext
  constructor
  · rintro ⟨d, hd, r, hr, hu, hdd, v, hv, hh⟩
    refine ⟨d, hd, r, hr, hu, hdd, v, hv, fun i hi => ?_⟩
    rw [← aux i hi d hd]
    exact hh i hi
  · rintro ⟨d, hd, r, hr, hu, hdd, v, hv, hh⟩
    refine ⟨d, hd, r, hr, hu, hdd, v, hv, fun i hi => ?_⟩
    rw [aux i hi d hd]
    exact hh i hi

end PrimitiveGrowth

end
