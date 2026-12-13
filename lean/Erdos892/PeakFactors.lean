module

public import Erdos892.PeakSieve
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Keeping an odd squarefree cofactor

After removing the two exceptional families, each remaining integer
admits a representation using a bounded multiplier and an odd squarefree
cofactor. We do not need unique factorization into these two parts.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.PeakLP

def squares (D X : ℕ) : Finset ℕ :=
  (Ico D X).biUnion fun j =>
    (Icc 1 (X/(j+1)^2)).image ((j+1)^2 * ·)

theorem squares_of_dvd {D X n k : ℕ} (hn : n ∈ Icc 1 X)
    (hk : D < k) (h : k^2 ∣ n) : n ∈ squares D X := by
  obtain ⟨hn,hx⟩ := mem_Icc.mp hn
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨m,rfl⟩ := h
    have hm : 1 ≤ m := Nat.pos_of_mul_pos_left hn
    have hp : 0 < (k+1)^2 := Nat.pow_pos (Nat.succ_pos _)
    have hu : (k+1)^2 ≤ X := (Nat.le_mul_of_pos_right _ hm).trans hx
    have hle : k+1 ≤ (k+1)^2 := by nlinarith
    refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨by omega,by omega⟩,mem_image.mpr
      ⟨m,mem_Icc.mpr ⟨hm,?_⟩,rfl⟩⟩
    rw [Nat.le_div_iff_mul_le hp, mul_comm]
    exact hx

private theorem telescopes {D X : ℕ} (hD : 0 < D) (hX : D ≤ X) :
    ∑ j ∈ Ico D X, (1:ℝ)/(j+1)^2 ≤ 1/(D:ℝ) := by
  calc
    _ ≤ ∑ j ∈ Ico D X, ((-(1/(↑(j+1:ℕ):ℝ))) - (-(1/(j:ℝ)))) := by
      refine sum_le_sum fun j hj => ?_
      have hp : (0:ℝ) < j := by exact_mod_cast hD.trans_le (mem_Ico.mp hj).1
      have hq : (0:ℝ) < (j:ℝ)+1 := by linarith
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [sum_Ico_sub (fun i => -(1/(i:ℝ))) hX]
      linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) X)]

theorem squares_bound {D : ℕ} (hD : 0 < D) (X : ℕ) :
    ((squares D X).card : ℝ) ≤ (X:ℝ)/D := by
  by_cases hX : D ≤ X
  · have hn : (squares D X).card ≤ ∑ j ∈ Ico D X, X/(j+1)^2 :=
      card_biUnion_le.trans (sum_le_sum fun j _ =>
        card_image_le.trans (le_of_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])))
    calc
      _ ≤ ∑ j ∈ Ico D X, ((X/(j+1)^2 : ℕ):ℝ) := by exact_mod_cast hn
      _ ≤ ∑ j ∈ Ico D X, (X:ℝ) * (1/(j+1:ℝ)^2) := by
        refine sum_le_sum fun j _ => Nat.cast_div_le.trans ?_
        push_cast
        exact le_of_eq (by ring)
      _ ≤ (X:ℝ) * (1/(D:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (telescopes hD hX) (Nat.cast_nonneg _)
      _ = _ := by ring
  · have he : Ico D X = ∅ := Ico_eq_empty_of_le (by omega)
    simpa [squares, he] using div_nonneg (Nat.cast_nonneg (α := ℝ) X) (Nat.cast_nonneg D)

def usable (m : ℕ) : Prop := 0 < m ∧ Squarefree m ∧ ¬2 ∣ m

theorem strip_two {m : ℕ} (hp : 0 < m) (hs : Squarefree m) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 2 ∧ usable b ∧ a*b = m := by
  by_cases ht : 2 ∣ m
  · obtain ⟨b,rfl⟩ := ht
    refine ⟨2,b,by decide,le_rfl,⟨Nat.pos_of_mul_pos_left hp,
      hs.squarefree_of_dvd (dvd_mul_left _ _),?_⟩,rfl⟩
    intro hd
    exact Nat.prime_two.not_isUnit (hs 2 (Nat.mul_dvd_mul_left 2 hd))
  · exact ⟨1,m,le_rfl,by decide,⟨hp,hs,ht⟩,one_mul _⟩

def top (D B : ℕ) := 2 * D^3 * B

def kept (D B X : ℕ) : Finset ℕ :=
  Icc 1 X \ (misses D B X ∪ squares D X)

/-- No uniqueness of the chosen representation is assumed. -/
theorem kept_factors {D B X n : ℕ} (hn : n ∈ kept D B X) :
    ∃ d ∈ Icc D (top D B), ∃ m : ℕ, usable m ∧ d*m = n := by
  obtain ⟨hx,hno⟩ := mem_sdiff.mp hn
  have h : ∃ e ∈ Icc D (D*B), e ∣ n := by
    by_contra! h
    exact hno (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  obtain ⟨e,he,hdiv⟩ := h
  obtain ⟨hp,hu⟩ := mem_Icc.mp he
  obtain ⟨r,hr⟩ := hdiv
  have h0 : 0 < e*r := hr ▸ (mem_Icc.mp hx).1
  obtain ⟨a,b,ha,hb,hba,hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_mul_pos_left h0)
  have hbD : b ≤ D := by
    by_contra! h
    have hd : b^2 ∣ n := by rw [hr, ← hba]; exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
    exact hno (mem_union_right _ (squares_of_dvd hx h hd))
  obtain ⟨c,m,hc,hc2,hm,hcm⟩ := strip_two ha hs
  refine ⟨e*b^2*c,mem_Icc.mpr ⟨?_,?_⟩,m,hm,?_⟩
  · exact (hp.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb))).trans
      (Nat.le_mul_of_pos_right _ hc)
  · apply (Nat.mul_le_mul (Nat.mul_le_mul hu (Nat.pow_le_pow_left hbD 2)) hc2).trans
    unfold top
    exact le_of_eq (by ring)
  · rw [mul_assoc, hcm, mul_assoc, hba, ← hr]

theorem lost_bound {D B X : ℕ} (hD : 1 < D) :
    (((Icc 1 X \ kept D B X).card : ℕ) : ℝ) ≤
      rate B * H D * X + (D:ℝ) * B.factorial + (X:ℝ)/D := by
  have sub : Icc 1 X \ kept D B X ⊆ misses D B X ∪ squares D X := by
    intro n hn
    obtain ⟨hi,he⟩ := mem_sdiff.mp hn
    exact by_contra fun h => he (mem_sdiff.mpr ⟨hi,h⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  exact le_trans (by exact_mod_cast b)
    (add_le_add (misses_bound hD B X) (squares_bound (Nat.zero_lt_of_lt hD) X))

/-- The same multiplier range works uniformly over all sufficiently large X. -/
theorem kept_mass {D B X : ℕ} {f : ℕ → ℝ} {δ : ℝ} (hD : 1 < D)
    (hr : rate B * H D ≤ δ/8) (hd : 1/(D:ℝ) ≤ δ/8)
    (hx : (D:ℝ) * B.factorial ≤ δ/4 * X)
    (hf : ∀ n ∈ Icc 1 X, f n ≤ 1)
    (hs : δ * X ≤ ∑ n ∈ Icc 1 X, f n) :
    δ/2 * X ≤ ∑ n ∈ kept D B X, f n := by
  have hn : kept D B X ⊆ Icc 1 X := sdiff_subset
  have hsum := sum_sdiff hn (f := f)
  have hsmall : (∑ n ∈ Icc 1 X \ kept D B X, f n) ≤
      (((Icc 1 X \ kept D B X).card : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Icc 1 X \ kept D B X, (1:ℝ) :=
        sum_le_sum fun n h => hf n (mem_sdiff.mp h).1
      _ = _ := by simp
  have h₁ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) X)
  have h₂ := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) X)
  rw [one_div, mul_comm (D:ℝ)⁻¹, ← div_eq_mul_inv] at h₂
  linarith [hsmall.trans (lost_bound hD)]

end PrimitiveGrowth.PeakLP
