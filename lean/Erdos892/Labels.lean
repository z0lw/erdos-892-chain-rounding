module

public import Erdos892.Packing
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith

/-!
# Primitive labels on all large scales

Bertrand's postulate supplies a coarse grid of primes p. Each one is
refined by multiplying by r², k < r ≤ 2k. The new labels remain
incomparable. We need relative gaps for the squares of the labels.
-/

namespace PrimitiveGrowth

private def labels (k : ℕ) : Set ℕ :=
  {s | ∃ p r : ℕ, p.Prime ∧ 2*k < p ∧ k < r ∧ r ≤ 2*k ∧ p * r^2 = s}

private theorem labels_primitive (k : ℕ) : Primitive (labels k) := by
  constructor
  · rintro _ ⟨p, r, hp, _, hr, _, rfl⟩
    exact Nat.mul_pos hp.pos (pow_pos (Nat.zero_le k |>.trans_lt hr) _)
  · rintro _ ⟨p, r, hp, hp', hr, hr', rfl⟩ _ ⟨q, s, hq, hq', hs, hs', rfl⟩ hd
    have hpd : p ∣ q * s ^ 2 := (dvd_mul_right p _).trans hd
    have hs0 : 0 < s := (Nat.zero_le k).trans_lt hs
    have hn : ¬ p ∣ s ^ 2 := fun h => (Nat.not_dvd_of_pos_of_lt hs0 (hs'.trans_lt hp'))
      (hp.dvd_of_dvd_pow h)
    have he := (hq.dvd_iff_eq hp.ne_one).mp ((hp.dvd_mul.mp hpd).resolve_right hn)
    subst q
    have hd2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
    have hrs : r ∣ s := square_label ((Nat.zero_le k).trans_lt hr) hs0
      (show Squarefree (1 : ℕ) from squarefree_one) (a := 1) (by simpa using hd2)
    rw [(interval_labels k).2 r ⟨hr, hr'⟩ s ⟨hs, hs'⟩ hrs]

private theorem cross {f : ℕ → ℝ} {x : ℝ} {a b : ℕ}
    (hab : a ≤ b) (ha : f a ≤ x) (hb : x < f b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≤ x ∧ x < f (i+1) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact (hb.not_ge ha).elim
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra hn
      have : a = b+1 := by omega
      subst a
      exact (hb.not_ge ha).elim
    by_cases h : x < f b
    · obtain ⟨i, hi, hi', h1, h2⟩ := ih hab' h
      exact ⟨i, hi, by omega, h1, h2⟩
    · exact ⟨b, hab', Nat.lt_succ_self _, le_of_not_gt h, hb⟩

private def weight (p r : ℕ) : ℝ := ((p * r ^ 2 : ℕ) : ℝ) ^ 2

private theorem weight_step (p r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (he : 15 ≤ ε * r) :
    weight p (r+1) ≤ (1+ε) * weight p r := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (r : ℝ) ≤ (r : ℝ)^2 := by nlinarith
  have h3 : (r : ℝ)^2 ≤ (r : ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have ha := mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ (r : ℝ)^3 by positivity)
  have hb : ((r : ℝ)+1)^4 ≤ (1+ε)*(r : ℝ)^4 := by linarith
  unfold weight
  push_cast
  convert mul_le_mul_of_nonneg_left hb (sq_nonneg (p : ℝ)) using 1 <;> ring

/-- At every sufficiently large real scale x there is one of a
fixed primitive family of labels whose square lies in [x,(1+ε)x].
The threshold is explicit in k, where k ≥ 3 and k ε ≥ 15. -/
public theorem dense_square_labels (k : ℕ) (hk : 3 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (he : 15 ≤ ε * k) :
    ∃ I : Set ℕ, Primitive I ∧ ∀ x : ℝ, ((2*k : ℕ) : ℝ)^6 ≤ x →
      ∃ s ∈ I, x ≤ (s : ℝ)^2 ∧ (s : ℝ)^2 ≤ (1+ε)*x := by
  refine ⟨labels k, labels_primitive k, fun x hx => ?_⟩
  have hlo : weight (2*k) (2*k) ≤ x := by
    unfold weight
    push_cast at hx ⊢
    convert hx using 1
    ring
  obtain ⟨b, hb⟩ := exists_nat_gt x
  have hgb : x < weight (b+2*k) (2*k) := by
    have hv : b ≤ (b+2*k)*(2*k)^2 := by
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    have hv' : 1 ≤ (b+2*k)*(2*k)^2 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hs : b ≤ ((b+2*k)*(2*k)^2)^2 :=
      hv.trans (by rw [sq ((b+2*k)*(2*k)^2)]; exact Nat.le_mul_of_pos_right _ hv')
    unfold weight
    exact hb.trans_le (by exact_mod_cast hs)
  obtain ⟨m, hm, -, hmlo, hmhi⟩ := cross (f := fun z => weight z (2*k))
    (Nat.le_add_left (2*k) b) hlo hgb
  obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp0 : 2*k < p := hm.trans_lt hmp
  have hstart : weight p (k+1) ≤ x := by
    apply le_trans _ hmlo
    have h1 : 2 * (k+1)^2 ≤ (2*k)^2 := by nlinarith
    have h2 : p * (k+1)^2 ≤ m * (2*k)^2 := calc
      _ ≤ (2*m)*(k+1)^2 := Nat.mul_le_mul_right _ hpm
      _ = m*(2*(k+1)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
    unfold weight
    exact_mod_cast Nat.pow_le_pow_left h2 2
  have hend : x < weight p (2*k) := by
    refine lt_of_lt_of_le hmhi ?_
    unfold weight
    exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right ((2*k)^2) hmp) 2
  obtain ⟨r, hr, hr', hrlo, hrhi⟩ :=
    cross (f := weight p) (show k+1 ≤ 2*k by omega) hstart hend
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (show (k : ℝ) ≤ r by exact_mod_cast (show k ≤ r by omega)) hε.le)
  refine ⟨p * (r+1)^2, ⟨p, r+1, hp, hp0, by omega, by omega, rfl⟩, hrhi.le, ?_⟩
  exact (weight_step p r (by omega) he').trans (mul_le_mul_of_nonneg_left hrlo (by linarith))

end PrimitiveGrowth
