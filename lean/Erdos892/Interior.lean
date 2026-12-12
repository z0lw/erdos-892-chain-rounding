module

public import Erdos892.Classification
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Strictly fractional weights suffice

For h positive, allow only the closed interval [1/(4h²),1/2]. In this
smaller box every positive simultaneous count profile can still be
achieved up to a factor of four. The penalty remains a polynomial.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

noncomputable def floorWeight (h : ℕ) : ℝ := 1 / (4 * (h : ℝ) * h)

def Interior (h : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ a ∈ Icc 1 h, floorWeight h ≤ w a ∧ w a ≤ 1 / 2

theorem floorWeight_pos {h : ℕ} (hh : 0 < h) : 0 < floorWeight h := by
  unfold floorWeight
  positivity

theorem floorWeight_eq {h : ℕ} (hh : 0 < h) :
    (h : ℝ) * ((h : ℝ) * floorWeight h) = 1 / 4 := by
  have hne : (h : ℝ) ≠ 0 := by positivity
  unfold floorWeight
  field_simp

theorem floorWeight_le {h : ℕ} (hh : 0 < h) : floorWeight h ≤ 1 / 2 := by
  have ho : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hp := (floorWeight_pos hh).le
  have h1 := le_mul_of_one_le_left hp ho
  have h2 := le_mul_of_one_le_left (hp.trans h1) ho
  linarith [floorWeight_eq hh]

theorem interior_box {h : ℕ} (hh : 0 < h) {w : ℕ → ℝ} (hw : Interior h w) :
    ∀ n ∈ Icc 1 h, 0 ≤ w n ∧ w n ≤ 1 := by
  intro n hn
  exact ⟨(floorWeight_pos hh).le.trans (hw n hn).1, (hw n hn).2.trans (by norm_num)⟩

/-- A two-valued, strictly positive weight used to prove necessity. -/
noncomputable def shade (h : ℕ) (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then 1 / 2 else floorWeight h

theorem shade_mem {h : ℕ} (hh : 0 < h) (A : Set ℕ) : Interior h (shade h A) := by
  classical
  intro n _
  by_cases hn : n ∈ A
  · simp only [shade, ite_eq_left hn]
    exact ⟨floorWeight_le hh, le_rfl⟩
  · simp only [shade, ite_eq_right hn]
    exact ⟨le_rfl, floorWeight_le hh⟩

theorem upper_sum {s : Finset ℕ} {h : ℕ} (hs : s ⊆ Icc 1 h)
    {w : ℕ → ℝ} {z : ℝ} (hz : 0 ≤ z) (hw : ∀ a ∈ s, w a ≤ z) :
    ∑ a ∈ s, w a ≤ (h : ℝ) * z := by
  have hc : s.card ≤ h := by simpa using card_le_card hs
  calc
    _ ≤ ∑ _a ∈ s, z := sum_le_sum hw
    _ = (s.card : ℝ) * z := by simp
    _ ≤ (h : ℝ) * z := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hz

theorem shade_term {h : ℕ} (hh : 0 < h) {A : Set ℕ} (hA : Primitive A) (a : ℕ) :
    mark A (1 / 2) a - h * floorWeight h ≤
      Quadratic.term (· ∣ ·) (Icc 1 h) (shade h A) a := by
  classical
  let s := Quadratic.above (· ∣ ·) (Icc 1 h) a
  have hs : s ⊆ Icc 1 h := filter_subset _ _
  have hp := (floorWeight_pos hh).le
  have hup : 0 ≤ (h : ℝ) * floorWeight h := mul_nonneg (Nat.cast_nonneg _) hp
  change mark A (1 / 2) a - h * floorWeight h ≤
    shade h A a * (1 - ∑ b ∈ s, shade h A b)
  by_cases ha : a ∈ A
  · have hu : (∑ b ∈ s, shade h A b) ≤ h * floorWeight h := by
      refine upper_sum hs hp (fun b hb => ?_)
      obtain ⟨_, hdiv, hne⟩ := mem_filter.mp hb
      have hnot : b ∉ A := fun hm => hne (hA.2 _ ha _ hm hdiv).symm
      simp [shade, hnot]
    have hw : shade h A a = 1 / 2 := by simp [shade, ha]
    have hm : mark A (1 / 2) a = 1 / 2 := by simp [mark, ha]
    rw [hw, hm]
    linarith
  · have hu : (∑ b ∈ s, shade h A b) ≤ (h : ℝ) * 1 :=
      upper_sum hs zero_le_one fun b hb => (interior_box hh (shade_mem hh A) b (hs hb)).2
    have hw : shade h A a = floorWeight h := by simp [shade, ha]
    have hm : mark A (1 / 2) a = 0 := by simp [mark, ha]
    rw [hw, hm]
    linarith [mul_le_mul_of_nonneg_left hu hp]

theorem sum_mark (A : Set ℕ) (z : ℝ) (x : ℕ) :
    (∑ a ∈ Icc 1 x, mark A z a) = ((trunc A x).card : ℝ) * z := by
  classical
  change (∑ a ∈ Icc 1 x, if a ∈ A then z else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem value_shade_lower {h : ℕ} (hh : 0 < h) {A : Set ℕ} (hA : Primitive A)
    {x : ℕ} (hx : x ≤ h) :
    ((trunc A x).card : ℝ) / 2 - 1 / 4 ≤ value h (shade h A) x := by
  have he : (∑ _a ∈ Icc 1 x, (h : ℝ) * floorWeight h) ≤ 1 / 4 := by
    have hsub : Icc 1 x ⊆ Icc 1 h :=
      fun _ ha => mem_Icc.mpr ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2.trans hx⟩
    exact (upper_sum hsub (w := fun _ => (h : ℝ) * floorWeight h)
      (mul_nonneg (Nat.cast_nonneg _) (floorWeight_pos hh).le) (fun _ _ => le_rfl)).trans_eq
      (floorWeight_eq hh)
  have hterm := sum_le_sum (s := Icc 1 x) (fun a _ => shade_term hh hA a)
  rw [sum_sub_distrib, sum_mark] at hterm
  unfold value Quadratic.score
  linarith

/-- Every positive count is preserved up to a factor of four, simultaneously. -/
theorem value_shade {h : ℕ} (hh : 0 < h) {A : Set ℕ} (hA : Primitive A)
    {x : ℕ} (hx : x ≤ h) (hp : 0 < (trunc A x).card) :
    ((trunc A x).card : ℝ) / 4 ≤ value h (shade h A) x := by
  have ho : (1 : ℝ) ≤ (trunc A x).card := by exact_mod_cast hp
  linarith [value_shade_lower hh hA hx]

end PrimitiveGrowth

end
