module

public import Erdos892.Coding
public import Erdos892.Classification
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Packing multiple primitive sets into one

The squarefree encoding lets us attach the square of any auxiliary label.
Divisibility forces divisibility of the labels. A primitive label set
therefore separates all the input sets, even if the sets coincide.
-/

open Finset

namespace PrimitiveGrowth

/-- Recover divisibility of the square labels when the target residual
factor is squarefree. -/
theorem square_label {i j a b : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hb : Squarefree b) (hd : i ^ 2 * a ∣ j ^ 2 * b) : i ∣ j := by
  have h : i ^ 2 ∣ j ^ 2 * b := (dvd_mul_right _ _).trans hd
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hi.ne')
    (mul_ne_zero (pow_ne_zero 2 hj.ne') hb.ne_zero)).mpr h
  rw [Nat.factorization_mul (pow_ne_zero 2 hj.ne') hb.ne_zero,
    Nat.factorization_pow, Nat.factorization_pow] at hle
  apply (Nat.factorization_le_iff_dvd hi.ne' hj.ne').mp
  intro p
  have h1 := hle p
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 := hb.natFactorization_le_one p
  omega

/-- The linear overhead of encoding a set with label i. -/
def cost (i : ℕ) : ℕ := i ^ 2 * 16384

theorem cost_pos {j : ℕ} (hj : 0 < j) : 0 < cost j :=
  Nat.mul_pos (pow_pos hj _) (by decide)

theorem cost_mono : Monotone cost :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)

/-- The encoding map does not depend on the label set or the input sets. -/
theorem universal_packing :
    ∃ F : ℕ → ℕ → ℕ,
      (∀ i n : ℕ, 0 < i → 0 < n → 0 < F i n ∧ F i n ≤ cost i * n) ∧
      (∀ i j m n : ℕ, 0 < i → 0 < j → 0 < n → F i m ∣ F j n → i ∣ j) ∧
      ∀ i m n : ℕ, 0 < i → 0 < m → 0 < n → F i m ∣ F i n → m ∣ n := by
  obtain ⟨f, hf, href⟩ := squarefree_encoding
  refine ⟨fun i n => i ^ 2 * f n, ?_, ?_, ?_⟩
  · intro i n hi hn
    obtain ⟨hl, hu, _⟩ := hf n hn
    refine ⟨Nat.mul_pos (pow_pos hi _) ((Nat.zero_le _).trans_lt hl), ?_⟩
    rw [cost, mul_assoc]
    exact Nat.mul_le_mul_left _ hu
  · intro i j m n hi hj hn hd
    exact square_label hi hj (hf n hn).2.2 hd
  · intro i m n hi hm hn hd
    exact href m n hm hn ((Nat.mul_dvd_mul_iff_left (pow_pos hi 2)).mp hd)

/-- A finite or countable family of primitive sets gets disjoint images
in a single primitive set. The distortion of the image with label i is
at most 16384 i², independently of the other labels. -/
theorem pack {I : Set ℕ} (hI : Primitive I) {A : ℕ → Set ℕ}
    (ha : ∀ i ∈ I, Primitive (A i)) :
    ∃ (B : Set ℕ) (F : ℕ → ℕ → ℕ), Primitive B ∧
      (∀ i ∈ I, ∀ n ∈ A i, F i n ∈ B ∧ F i n ≤ cost i * n) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ m ∈ A i, ∀ n ∈ A j, F i m = F j n → i = j ∧ m = n := by
  obtain ⟨F, hb, hl, hr⟩ := universal_packing
  let B := {y | ∃ i ∈ I, ∃ n ∈ A i, F i n = y}
  have hc (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (m : ℕ) (hm : m ∈ A i)
      (n : ℕ) (hn : n ∈ A j) (hd : F i m ∣ F j n) : i = j ∧ m = n := by
    have he := hI.2 i hi j hj (hl i j m n (hI.1 i hi) (hI.1 j hj) ((ha j hj).1 n hn) hd)
    subst j
    exact ⟨rfl, (ha i hi).2 m hm n hn
      (hr i m n (hI.1 i hi) ((ha i hi).1 m hm) ((ha i hi).1 n hn) hd)⟩
  refine ⟨B, F, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨i, hi, n, hn, rfl⟩
    exact (hb i n (hI.1 i hi) ((ha i hi).1 n hn)).1
  · rintro _ ⟨i, hi, m, hm, rfl⟩ _ ⟨j, hj, n, hn, rfl⟩ hd
    obtain ⟨rfl, rfl⟩ := hc i hi j hj m hm n hn hd
    rfl
  · intro i hi n hn
    exact ⟨⟨i, hi, n, hn, rfl⟩, (hb i n (hI.1 i hi) ((ha i hi).1 n hn)).2⟩
  · intro i hi j hj m hm n hn he
    exact hc i hi j hj m hm n hn (dvd_of_eq he)

theorem interval_labels (m : ℕ) :
    Primitive {j : ℕ | m < j ∧ j ≤ 2 * m} := by
  constructor
  · exact fun j hj => (Nat.zero_le m).trans_lt hj.1
  · intro i hi j hj hdiv
    exact (Nat.eq_of_dvd_of_lt_two_mul ((Nat.zero_le m).trans_lt hj.1).ne' hdiv
      (hj.2.trans_lt (Nat.mul_lt_mul_of_pos_left hi.1 (by decide)))).symm

/-- The loss of a factor m in counts can be removed at cost at most
65536 m² in the cutoffs. This applies to *all* cutoffs at once. -/
theorem amplify {A : Set ℕ} (hA : Primitive A) (m : ℕ) :
    ∃ B : Set ℕ, Primitive B ∧
      ∀ x : ℕ, m * (trunc A x).card ≤ (trunc B (cost (2 * m) * x)).card := by
  classical
  obtain ⟨B, F, hB, hF, hinj⟩ :=
    pack (interval_labels m) (A := fun _ => A) (fun _ _ => hA)
  refine ⟨B, hB, fun x => ?_⟩
  let label (j : Fin m) := m + j.val + 1
  have hlabel (j : Fin m) : m < label j ∧ label j ≤ 2 * m := by
    dsimp [label]
    omega
  let φ (p : Fin m × ↥(trunc A x)) : ↥(trunc B (cost (2 * m) * x)) := by
    have h := hlabel p.1
    obtain ⟨hn, ha⟩ := mem_trunc.mp p.2.property
    obtain ⟨hy, hub⟩ := hF (label p.1) h p.2.val ha
    exact ⟨F (label p.1) p.2.val, mem_trunc.mpr
      ⟨⟨hB.1 _ hy, hub.trans (Nat.mul_le_mul (cost_mono h.2) hn.2)⟩, hy⟩⟩
  have hφ : Function.Injective φ := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    obtain ⟨hij, huv⟩ := hinj _ (hlabel i) _ (hlabel j)
      _ (mem_trunc.mp u.property).2 _ (mem_trunc.mp v.property).2
      (congrArg Subtype.val h)
    have he : i = j := by
      apply Fin.ext
      dsimp [label] at hij
      omega
    exact Prod.ext he (Subtype.ext huv)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective φ hφ

end PrimitiveGrowth

end
