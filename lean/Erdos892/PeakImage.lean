module

public import Erdos892.PeakMass
public import Erdos892.SquareLabel
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the threshold set to a single primitive set

The rank is obtained by taking the integer part of the averaged
potential divided by the threshold. The labels are odd integers in
(2K, 4K]. Squaring separates the labels even when they share factors
with the cofactor. The extra element 2 covers the small cutoffs.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.PeakLP

noncomputable def rank (z : ℕ → ℝ) (R : ℕ) (η : ℝ) (m : ℕ) :=
  ⌊avg z R m / η⌋₊

noncomputable def tag (z : ℕ → ℝ) (R K : ℕ) (η : ℝ) (m : ℕ) :=
  2*K + 2*rank z R η m + 1

theorem tag_odd (z : ℕ → ℝ) (R K : ℕ) (η : ℝ) (m : ℕ) :
    Odd (tag z R K η m) := by
  exact ⟨K+rank z R η m, by unfold tag; ring⟩

theorem Plan.rank_lt {f z : ℕ → ℝ} (hf : Plan f z) {R K m : ℕ}
    {η : ℝ} (hp : 0 < η) (hK : H R < K * η) (hm : 0 < m) :
    rank z R η m < K := by
  have hb := hf.avg_box R hm
  apply (Nat.floor_lt (div_nonneg (hb.1.trans hb.2.1) hp.le)).mpr
  exact (div_lt_iff₀ hp).mpr (hb.2.2.trans_lt hK)

theorem Plan.rise {f z : ℕ → ℝ} (hf : Plan f z) {R m n : ℕ}
    {η : ℝ} (hp : 0 < η) (hm : m ∈ high f R η) (hn : n ∈ high f R η)
    (hlt : m < n) (hdv : m ∣ n) : rank z R η m < rank z R η n := by
  have hb := hf.avg_box R hm.1.1
  have hl := Nat.floor_le (div_nonneg (hb.1.trans hb.2.1) hp.le)
  have hu := (le_div_iff₀ hp).mp hl
  have h := (add_le_add (le_refl (avg z R m)) hn.2).trans (hf.avg_step R hm.1.1 hlt hdv)
  unfold rank
  apply Nat.le_floor
  rw [Nat.cast_succ, le_div_iff₀ hp, add_mul, one_mul]
  exact (add_le_add hu le_rfl).trans h

theorem Plan.tag_interval {f z : ℕ → ℝ} (hf : Plan f z) {R K m : ℕ}
    {η : ℝ} (hp : 0 < η) (hK : H R < K * η) (hm : 0 < m) :
    2*K < tag z R K η m ∧ tag z R K η m ≤ 2*(2*K) := by
  have := hf.rank_lt hp hK hm
  unfold tag
  omega

noncomputable def encode (z : ℕ → ℝ) (R K : ℕ) (η : ℝ) (m : ℕ) :=
  (tag z R K η m)^2 * m

noncomputable def family (f z : ℕ → ℝ) (R K : ℕ) (η : ℝ) : Set ℕ :=
  insert 2 ((encode z R K η) '' high f R η)

theorem Plan.recover_index {f z : ℕ → ℝ} (hf : Plan f z) {R K m n : ℕ}
    {η : ℝ} (hp : 0 < η) (hK : H R < K * η)
    (hm : m ∈ high f R η) (hn : n ∈ high f R η)
    (hd : encode z R K η m ∣ encode z R K η n) : m = n := by
  have hi := hf.tag_interval hp hK hm.1.1
  have hj := hf.tag_interval hp hK hn.1.1
  have h₁ : 0 < tag z R K η m := Nat.zero_lt_of_lt hi.1
  have h₂ : 0 < tag z R K η n := Nat.zero_lt_of_lt hj.1
  have eq := (interval_labels (2*K)).2 _ hi _ hj
    (square_label h₁ h₂ hn.1.2.1 hd)
  unfold encode at hd
  rw [eq] at hd
  have he := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos h₂ (n := 2))).mp hd
  rcases (Nat.le_of_dvd hn.1.1 he).eq_or_lt with h | h
  · exact h
  have := hf.rise hp hm hn h he
  unfold tag at eq
  omega

theorem Plan.encode_bounds {f z : ℕ → ℝ} (hf : Plan f z) {R K m : ℕ}
    {η : ℝ} (hp : 0 < η) (hK : H R < K * η) (hm : m ∈ high f R η) :
    2 < encode z R K η m ∧ ¬ 2 ∣ encode z R K η m ∧
    encode z R K η m ≤ (4*K)^2*m := by
  have hi := hf.tag_interval hp hK hm.1.1
  have hpos := hf.rank_lt hp hK hm.1.1
  unfold encode
  refine ⟨?_,?_,Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by omega) 2)⟩
  · have ht : 2 < tag z R K η m := by omega
    have hs : tag z R K η m ≤ (tag z R K η m)^2 := by nlinarith
    exact (ht.trans_le hs).trans_le (Nat.le_mul_of_pos_right _ hm.1.1)
  · intro h
    rw [pow_two] at h
    have h' := (Nat.prime_two.dvd_mul.mp h).resolve_right hm.1.2.2
    have hno := (tag_odd z R K η m).not_two_dvd_nat
    exact hno ((Nat.prime_two.dvd_mul.mp h').resolve_left hno)

theorem Plan.primitive_family {f z : ℕ → ℝ} (hf : Plan f z) {R K : ℕ}
    {η : ℝ} (hp : 0 < η) (hK : H R < K * η) : Primitive (family f z R K η) := by
  constructor
  · rintro _ (rfl | ⟨m,hm,rfl⟩)
    · decide
    · exact Nat.zero_lt_of_lt (hf.encode_bounds hp hK hm).1
  · rintro _ (rfl | ⟨m,hm,rfl⟩) _ (rfl | ⟨n,hn,rfl⟩) hd
    · rfl
    · exact ((hf.encode_bounds hp hK hn).2.1 hd).elim
    · exact ((hf.encode_bounds hp hK hm).1.not_ge (Nat.le_of_dvd (by decide) hd)).elim
    · rw [hf.recover_index hp hK hm hn hd]

theorem Plan.family_count {f z : ℕ → ℝ} (hf : Plan f z) {D R K : ℕ}
    {η : ℝ} (hp : 0 < η) (hK : H R < K * η) (hD : 0 < D) (hs : (4*K)^2 ≤ D) (X : ℕ) :
    (trunc (high f R η) (X/D)).card ≤ (trunc (family f z R K η) X).card := by
  apply card_le_card_of_injOn (encode z R K η)
  · intro m hm
    obtain ⟨⟨_,hx⟩,hm⟩ := mem_trunc.mp hm
    have hb := hf.encode_bounds hp hK hm
    have hle := (Nat.le_div_iff_mul_le hD).mp hx
    rw [mul_comm] at hle
    exact mem_trunc.mpr ⟨⟨Nat.zero_lt_of_lt hb.1,
      hb.2.2.trans ((Nat.mul_le_mul_right m hs).trans hle)⟩,
      Or.inr ⟨m,hm,rfl⟩⟩
  · intro m hm n hn he
    exact hf.recover_index hp hK (mem_trunc.mp hm).2 (mem_trunc.mp hn).2 (dvd_of_eq he)

end PrimitiveGrowth.PeakLP
