module

public import Erdos892.SparseClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Making every codeword odd and adjoining the left endpoint

The index set of powers of two is sparse. Encode the two-part as an
index and the odd part as the payload. The reserved primes are odd.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

def twos : Set ℕ := {a | ∃ i : ℕ, a = 2^i}

theorem budget_twos : Budget twos 10 := by
  refine ⟨by norm_num,fun n => ?_⟩
  have hs : trunc twos (16^(n+1)) ⊆ (range (4*(n+1)+1)).image (fun i => (2:ℕ)^i) := by
    intro a ha
    obtain ⟨⟨_,hu⟩,i,rfl⟩ := mem_trunc.mp ha
    rw [show 16 = (2:ℕ)^4 by decide,← pow_mul] at hu
    have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
    exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩
  have hb := (card_le_card hs).trans card_image_le
  rw [card_range] at hb
  have h := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at h
  linarith [cap_lb n,Nat.cast_nonneg (α := ℝ) n]

theorem odd_code :
    ∃ (K : ℕ) (G : ℕ → ℕ), 0 < K ∧
      (∀ n, 0 < n → 2 < G n ∧ ¬2 ∣ G n ∧ G n ≤ K * n) ∧
      ∀ m n, 0 < m → 0 < n → G m ∣ G n → m ∣ n := by
  obtain ⟨K,F,hF⟩ := code_for budget_twos
  have h : ∀ n : ℕ, ∃ i a, 0 < n → i ∈ twos ∧ 0 < i ∧
      0 < a ∧ ¬2 ∣ a ∧ i*a = n := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨k,a,ha,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
      refine ⟨2^k,a,fun _ => ⟨⟨k,rfl⟩,by positivity,?_,ha,he.symm⟩⟩
      exact Nat.pos_of_mul_pos_left (show 0 < 2^k*a by rw [← he];exact hn)
    · exact ⟨0,0,fun h => (hn h).elim⟩
  choose i a hd using h
  refine ⟨K,fun n => F (i n) (a n),hF.pos,?_,?_⟩
  · intro n hn
    obtain ⟨hi,hp,ha,ho,he⟩ := hd n hn
    have hh := hF.preserve _ hi hp _ ha ho
    exact ⟨hh.1,hh.2,(hF.bound _ hi hp _ ha).2.trans_eq (by rw [mul_assoc,he])⟩
  · intro m n hm hn hv
    obtain ⟨hi,hp,ha,_,he⟩ := hd m hm
    obtain ⟨hj,hq,hb,_,he'⟩ := hd n hn
    obtain ⟨hij,hab⟩ := hF.reflect _ hi hp _ hj hq _ _ ha hb hv
    calc
      m = i m * a m := he.symm
      _ ∣ i n * a n := by rw [hij];exact Nat.mul_dvd_mul_left _ hab
      _ = n := he'

theorem anchor :
    ∃ K : ℕ, 0 < K ∧ ∀ A : Set ℕ, Primitive A →
      ∃ B : Set ℕ, Primitive B ∧ 2 ∈ B ∧
        ∀ x, (trunc A x).card ≤ (trunc B (K * x)).card := by
  obtain ⟨K,F,hK,hf,hr⟩ := odd_code
  refine ⟨K,hK,fun A h => ?_⟩
  let B : Set ℕ := insert 2 (F '' A)
  have hj {m n : ℕ} (hm : m ∈ A) (hn : n ∈ A) (hd : F m ∣ F n) : m = n :=
    h.2 _ hm _ hn (hr _ _ (h.1 _ hm) (h.1 _ hn) hd)
  have hB : Primitive B := by
    constructor
    · rintro _ (rfl|⟨n,hn,rfl⟩)
      · decide
      · exact Nat.zero_lt_of_lt (hf _ (h.1 _ hn)).1
    · rintro _ (rfl|⟨m,hm,rfl⟩) _ (rfl|⟨n,hn,rfl⟩) hd
      · rfl
      · exact ((hf _ (h.1 _ hn)).2.1 hd).elim
      · exact ((hf _ (h.1 _ hm)).1.not_ge (Nat.le_of_dvd (by decide) hd)).elim
      · rw [hj hm hn hd]
  refine ⟨B,hB,Or.inl rfl,fun x => card_le_card_of_injOn F ?_ ?_⟩
  · intro n hn
    obtain ⟨⟨hp,hu⟩,hm⟩ := mem_trunc.mp hn
    have hmem : F n ∈ B := Or.inr ⟨n,hm,rfl⟩
    exact mem_trunc.mpr ⟨⟨hB.1 _ hmem,
      (hf _ hp).2.2.trans (Nat.mul_le_mul_left _ hu)⟩,hmem⟩
  · exact fun _ hm _ hn he => hj (mem_trunc.mp hm).2 (mem_trunc.mp hn).2 (dvd_of_eq he)

theorem finite_pack (m : ℕ) (hm : 0 < m) :
    ∃ K : ℕ, 0 < K ∧ ∀ A : ℕ → Set ℕ, (∀ i, Primitive (A i)) →
      ∃ B : Set ℕ, Primitive B ∧ ∀ X : ℕ,
        ∑ i ∈ Icc 1 m, (trunc (A i) X).card ≤ (trunc B (K * X)).card := by
  obtain ⟨C,hC⟩ := budget_finite (Icc 1 m)
  obtain ⟨K,hK,h⟩ := pack hC
  refine ⟨K*m,Nat.mul_pos hK hm,fun A hA => ?_⟩
  obtain ⟨B,hB,hb⟩ := h A (fun i _ _ => hA i)
  refine ⟨B,hB,fun X => ?_⟩
  have hu := hb m X
  have he : trunc (↑(Icc 1 m) : Set ℕ) m = Icc 1 m := by
    ext i;simp only [mem_trunc,mem_coe,mem_Icc,and_self]
  rw [he,mul_right_comm K X m] at hu
  refine le_trans (sum_le_sum fun i hi => card_le_card (trunc_mono (A i) ?_)) hu
  obtain ⟨hp,hle⟩ := mem_Icc.mp hi
  exact Nat.le_mul_of_pos_right _ (Nat.div_pos hle hp)

theorem join_pair :
    ∃ K : ℕ, 0 < K ∧ ∀ A C : Set ℕ, Primitive A → Primitive C →
      ∃ B : Set ℕ, Primitive B ∧
        (∀ X, (trunc A X).card ≤ (trunc B (K*X)).card) ∧
        (∀ X, (trunc C X).card ≤ (trunc B (K*X)).card) := by
  obtain ⟨K,hK,h⟩ := finite_pack 2 (by decide)
  refine ⟨K,hK,fun A C ha hc => ?_⟩
  let T (i : ℕ) := if i = 1 then A else C
  obtain ⟨B,hb,hB⟩ := h T (by intro i; unfold T;split <;> assumption)
  have hu (i X : ℕ) (hi : i ∈ Icc 1 2) :
      (trunc (T i) X).card ≤ (trunc B (K*X)).card :=
    (single_le_sum (f := fun j => (trunc (T j) X).card) (fun _ _ => Nat.zero_le _) hi).trans (hB X)
  exact ⟨B,hb,fun X => hu 1 X (by decide),fun X => hu 2 X (by decide)⟩

theorem repeat_set (m : ℕ) (hm : 0 < m) :
    ∃ K : ℕ, 0 < K ∧ ∀ A : Set ℕ, Primitive A →
      ∃ B : Set ℕ, Primitive B ∧ ∀ X, m * (trunc A X).card ≤ (trunc B (K*X)).card := by
  obtain ⟨K,hK,h⟩ := finite_pack m hm
  refine ⟨K,hK,fun A ha => ?_⟩
  obtain ⟨B,hb,hB⟩ := h (fun _ => A) (fun _ => ha)
  refine ⟨B,hb,fun X => ?_⟩
  have hu := hB X
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] at hu
  exact hu

end PrimitiveGrowth.Sparse

end
