module

public import Erdos892.PeakImage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing the parameters and obtaining a uniform density

Only the elementary dyadic harmonic bounds and arithmetic inequalities
are needed. With s a sufficiently large power of two we can take
D = 2^s, B = 2^(s²), K = s^6 and threshold s^(-3).
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.PeakLP

structure Settings (δ : ℝ) (D B K : ℕ) (η : ℝ) : Prop where
  large : 1 < D
  sparse : rate B * H D ≤ δ/8
  squares : 1/(D:ℝ) ≤ δ/8
  positive : 0 < η
  cutoff : η * H (top D B) ≤ δ/4
  ranks : H (top D B) < K * η
  fit : (4*K)^2 ≤ D

private theorem exponent (t : ℕ) (ht : 8 ≤ t) : 4 + t*12 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ]
    omega

private theorem fit_pow {t : ℕ} (ht : 8 ≤ t) :
    (4*((2^t)^6))^2 ≤ (2:ℕ)^(2^t) := by
  calc
    _ = (2:ℕ)^(4+t*12) := by
      rw [mul_pow, ← pow_mul, pow_add, pow_mul]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (exponent t ht)

private theorem top_H {s : ℕ} (hs : 1 ≤ s) :
    H (top (2^s) (2^(s^2))) ≤ 6 * (s:ℝ)^2 := by
  have he : top (2^s) (2^(s^2)) = 2^(1+s*3+s^2) := by
    unfold top
    rw [pow_add, pow_add, pow_one, pow_mul]
  rw [he]
  apply (H_dyadic _).2.trans
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  push_cast
  nlinarith

private theorem sparse_rate {s : ℕ} (hs : 1 ≤ s) :
    rate (2^(s^2)) * H (2^s) ≤ 4/(s:ℝ) := by
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : (0:ℝ) < s := by linarith
  have h : (s:ℝ)^2 / 2 ≤ H (2^(s^2)) := by
    apply le_trans _ (H_dyadic (s^2)).1
    push_cast
    linarith
  have q := (mul_le_mul_of_nonneg_left h (rate_nonneg _)).trans (rate_H _)
  have u : H (2^s) ≤ 2*(s:ℝ) := (H_dyadic s).2.trans (by linarith)
  apply (mul_le_mul_of_nonneg_left u (rate_nonneg _)).trans
  rw [le_div_iff₀ hpos]
  nlinarith

theorem settings {δ : ℝ} (hd : 0 < δ) :
    ∃ (D B K : ℕ) (η : ℝ), Settings δ D B K η := by
  obtain ⟨n,hn⟩ := exists_nat_gt (32/δ)
  let t := 8+n
  let s := 2^t
  have ht : 8 ≤ t := by dsimp [t]; omega
  have hts : 4 + t*12 ≤ s := exponent t ht
  have hs : 8 ≤ s := by omega
  have hsl : (8:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by linarith
  have hδ : 32 < (s:ℝ)*δ :=
    (div_lt_iff₀ hd).mp (hn.trans_le (by exact_mod_cast (show n ≤ s by dsimp [t] at *; omega)))
  have hr : 4/(s:ℝ) ≤ δ/8 := by rw [div_le_iff₀ hp]; linarith
  have htop := top_H (show 1 ≤ s by omega)
  have hse : s ≤ 2^s := by have := exponent s hs; omega
  have hD : 1 < 2^s := by omega
  refine ⟨2^s,2^(s^2),s^6,1/(s:ℝ)^3,hD,
    (sparse_rate (by omega)).trans hr,?_,one_div_pos.mpr (pow_pos hp _),?_,?_,fit_pow ht⟩
  · have hse' : (s:ℝ) ≤ ((2^s:ℕ):ℝ) := by exact_mod_cast hse
    apply (one_div_le_one_div_of_le hp hse').trans
    exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 4) hp.le).trans hr
  · apply (mul_le_mul_of_nonneg_left htop
      (one_div_nonneg.mpr (pow_nonneg hp.le 3))).trans
    calc
      _ = 6/(s:ℝ) := by field_simp
      _ ≤ δ/4 := by rw [div_le_iff₀ hp]; linarith
  · apply htop.trans_lt
    rw [← mul_div_assoc, mul_one]
    calc
      _ < (s:ℝ) * (s:ℝ)^2 := mul_lt_mul_of_pos_right (by linarith) (pow_pos hp 2)
      _ = ((s^6:ℕ):ℝ) / (s:ℝ)^3 := by push_cast; field_simp

/-- One primitive set simultaneously meets all the positive-density
    cutoffs. The loss is uniform over all input plans. -/
theorem round_peaks {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f z : ℕ → ℝ, Plan f z →
    ∃ A : Set ℕ, Primitive A ∧ ∀ X : ℕ, 2 ≤ X →
      δ * X ≤ ∑ n ∈ Icc 1 X, f n → c * X ≤ (trunc A X).card := by
  obtain ⟨D,B,K,η,h⟩ := settings hd
  let R := top D B
  let W : ℝ := (D:ℝ) * B.factorial + H R * R
  have hdp := Nat.zero_lt_of_lt h.large
  have hp : (0:ℝ) < (D:ℝ) * B.factorial := by
    exact mul_pos (by exact_mod_cast hdp) (by exact_mod_cast Nat.factorial_pos B)
  have hu : 0 ≤ H R * R := mul_nonneg (H_nonneg R) (Nat.cast_nonneg R)
  have hw : 0 < W := add_pos_of_pos_of_nonneg hp hu
  refine ⟨δ/4/W,div_pos (by linarith) hw,?_⟩
  intro f z hf
  let A := family f z R K η
  refine ⟨A,hf.primitive_family h.positive h.ranks,?_⟩
  intro X hX hx
  have htwo : 2 ∈ trunc A X := mem_trunc.mpr ⟨⟨by decide,hX⟩,Or.inl rfl⟩
  have hcnt : (1:ℝ) ≤ (trunc A X).card := by
    exact_mod_cast (show 1 ≤ (trunc A X).card from card_pos.mpr ⟨_,htwo⟩)
  rw [div_mul_eq_mul_div, div_le_iff₀ hw, mul_comm ((trunc A X).card : ℝ)]
  by_cases hb : (D:ℝ) * B.factorial ≤ δ/4 * X
  · have hl := hf.high_mass h.large h.sparse h.squares hb h.positive.le h.cutoff hx
    have hm : ((trunc (high f R η) (X/D)).card:ℝ) ≤ (trunc A X).card := by
      exact_mod_cast hf.family_count h.positive h.ranks hdp h.fit X
    have hk : H R * R ≤ W := le_add_of_nonneg_left hp.le
    exact hl.trans (mul_le_mul hk hm (Nat.cast_nonneg _) hw.le)
  · have hk : (D:ℝ) * B.factorial ≤ W := le_add_of_nonneg_right hu
    exact (le_of_not_ge hb).trans (hk.trans (le_mul_of_one_le_right hw.le hcnt))

end PrimitiveGrowth.PeakLP
