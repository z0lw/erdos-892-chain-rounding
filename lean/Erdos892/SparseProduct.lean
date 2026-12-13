module

public import Erdos892.SparseReserve
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the possible inputs to a reserved prime

Each extra prime costs a factor of at most one eighth of the kernel.
The convolution estimate absorbs the resulting recurrence.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

/-- All prime factors are reserved. In particular, 1 is supported. -/
def Supported (P : ℕ → Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → ∃ k : ℕ, p ∈ P k

/-- A count bound on positive indices in the first n+1 windows. -/
def Budget (I : Set ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, ((trunc I (16^(n+1))).card:ℝ) ≤ C * cap n

noncomputable def pairs (I : Set ℕ) (P : ℕ → Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((trunc I (16^(n+1))) ×ˢ (Icc 1 (16^(n+1)))).filter
    fun z => Supported P z.2 ∧ z.1 * z.2 ≤ 16^(n+1)

variable {I : Set ℕ} {P : ℕ → Finset ℕ} {C : ℝ}

theorem mem_pairs {n a b : ℕ} : (a,b) ∈ pairs I P n ↔
    a ∈ I ∧ 0 < a ∧ Supported P b ∧ a*b ≤ 16^(n+1) := by
  classical
  simp only [pairs, mem_filter, mem_product, mem_trunc, mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨ha,_⟩,hi⟩,_⟩,hs,hu⟩
    exact ⟨hi,ha,hs,hu⟩
  · rintro ⟨hi,ha,hs,hu⟩
    exact ⟨⟨⟨⟨ha,(Nat.le_mul_of_pos_right _ hs.1).trans hu⟩,hi⟩,
      hs.1,(Nat.le_mul_of_pos_left _ ha).trans hu⟩,hs,hu⟩

theorem Supported.quotient {m p : ℕ} (h : Supported P m) (hd : p ∣ m) :
    Supported P (m / p) := by
  have hq : 0 < m / p := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hd];exact h.1)
  exact ⟨hq,fun q hq' hdiv => h.2 q hq' (hdiv.trans (Nat.div_dvd_of_dvd hd))⟩

theorem factor_drop (hp : Reserve P) {n a b p k : ℕ} (ha : 0 < a)
    (hb : 0 < b) (h : a * b ≤ 16^(n+1)) (hk : p ∈ P k) (hd : p ∣ b) :
    k ≤ n ∧ a * (b/p) ≤ 16^(n-k+1) := by
  have hl := (hp.window k p hk).2.2.1
  have hh : 16^k < 16^(n+1) :=
    hl.trans_le ((Nat.le_of_dvd hb hd).trans ((Nat.le_mul_of_pos_left _ ha).trans h))
  have hkn : k ≤ n :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 16)).mp hh)
  refine ⟨hkn,Nat.le_of_mul_le_mul_left ?_ (show 0 < 16^k by positivity)⟩
  calc
    16^k * (a*(b/p)) ≤ p * (a*(b/p)) := Nat.mul_le_mul_right _ hl.le
    _ = a*b := by rw [mul_left_comm, Nat.mul_div_cancel' hd]
    _ ≤ 16^k * 16^(n-k+1) := by
      rw [← pow_add,← Nat.add_assoc,Nat.add_sub_of_le hkn]
      exact h

theorem recurrence (hp : Reserve P) (I : Set ℕ) (n : ℕ) :
    (pairs I P n).card ≤ (trunc I (16^(n+1))).card +
      ∑ k ∈ range (n+1), (P k).card * (pairs I P (n-k)).card := by
  let B := (trunc I (16^(n+1))).image (fun a => (a,1))
  let T (k : ℕ) := (P k ×ˢ pairs I P (n-k)).image
    (fun z => (z.2.1,z.1*z.2.2))
  have hsub : pairs I P n ⊆ B ∪ (range (n+1)).biUnion T := by
    rintro ⟨a,b⟩ h
    obtain ⟨hi,ha,hb,hu⟩ := mem_pairs.mp h
    by_cases he : b = 1
    · subst b
      rw [mul_one] at hu
      exact mem_union_left _ (mem_image.mpr ⟨a,mem_trunc.mpr ⟨⟨ha,hu⟩,hi⟩,rfl⟩)
    obtain ⟨p,hpr,hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨k,hk⟩ := hb.2 p hpr hd
    obtain ⟨hkn,hq⟩ := factor_drop hp ha hb.1 hu hk hd
    refine mem_union_right _ (mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hkn),?_⟩)
    exact mem_image.mpr ⟨(p,a,b/p),mem_product.mpr ⟨hk,
      mem_pairs.mpr ⟨hi,ha,hb.quotient hd,hq⟩⟩,Prod.ext rfl (Nat.mul_div_cancel' hd)⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_biUnion_le.trans ?_)))
  exact sum_le_sum fun k _ => card_image_le.trans (card_product _ _).le

theorem pairs_bound (hp : Reserve P) (hi : Budget I C) (n : ℕ) :
    ((pairs I P n).card:ℝ) ≤ 2 * C * cap n := by
  have hc := hi.1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrec := (Nat.cast_le (α := ℝ)).mpr (recurrence hp I n)
    rw [Nat.cast_add, Nat.cast_sum] at hrec
    refine hrec.trans ((add_le_add (hi.2 n) ?_).trans
      (show C * cap n + C * cap n ≤ 2 * C * cap n by linarith))
    calc
      _ ≤ ∑ k ∈ range (n+1), (C / 4) * (cap k * cap (n-k)) := by
          refine sum_le_sum fun k hk => ?_
          rw [Nat.cast_mul]
          by_cases hx : (P k).Nonempty
          · obtain ⟨p,hp'⟩ := hx
            have hk1 := (hp.window k p hp').1
            have hk2 := mem_range.mp hk
            have hu := ih (n-k) (by omega)
            exact (mul_le_mul (hp.max k) hu (Nat.cast_nonneg _)
              (by linarith [cap_pos k])).trans_eq (by ring)
          · rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero,zero_mul]
            exact mul_nonneg (by positivity) (mul_pos (cap_pos _) (cap_pos _)).le
      _ ≤ C * cap n := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (convolution n)
            (by positivity : 0 ≤ C/4)).trans_eq (by ring)

theorem supply (hp : Reserve P) (hi : Budget I C) :
    ∃ d : ℕ, ∀ n : ℕ, (pairs I P n).card ≤ (P (n+d)).card := by
  obtain ⟨a,ha⟩ := exists_nat_gt (32*C)
  let d := a+32
  refine ⟨d,fun n => ?_⟩
  have hC : 32*C ≤ (d:ℝ) + 1 := by dsimp [d];push_cast;linarith
  have hd : 32 ≤ n+d := by dsimp [d];omega
  have hle : ((pairs I P n).card:ℝ) ≤ (P (n+d)).card := by
    refine (pairs_bound hp hi n).trans (le_trans ?_ (hp.min _ hd))
    linarith [mul_le_mul_of_nonneg_right hC (cap_pos n).le,cap_le_shift n d]
  exact_mod_cast hle

/-- Assign distinct primes to all pairs of a budgeted index and a
supported positive integer, paying at most a common multiple of their
product. -/
theorem assignment (hp : Reserve P) (hi : Budget I C) :
    ∃ (K : ℕ) (q : ℕ → ℕ → ℕ), 0 < K ∧
      (∀ i ∈ I, 0 < i → ∀ m, Supported P m →
        (∃ j, q i m ∈ P j) ∧ q i m ≤ K * (i*m)) ∧
      ∀ i ∈ I, 0 < i → ∀ m, Supported P m →
      ∀ i' ∈ I, 0 < i' → ∀ m', Supported P m' → q i m = q i' m' → i = i' ∧ m = m' := by
  classical
  obtain ⟨d,hd⟩ := supply hp hi
  have h : ∀ n : ℕ, ∃ f : ℕ × ℕ → ℕ,
      (∀ z ∈ pairs I P n, f z ∈ P (n+d)) ∧ Set.InjOn f ↑(pairs I P n) := by
    intro n
    have hle := hd n
    rw [← Fintype.card_coe, ← Fintype.card_coe] at hle
    let e := Classical.choice (Function.Embedding.nonempty_of_card_le hle)
    let f (z : ℕ × ℕ) := if hz : z ∈ pairs I P n then (e ⟨z,hz⟩).val else 0
    refine ⟨f,fun z hz => ?_,fun x hx y hy eq => ?_⟩
    · simp only [f,dite_eq_left hz]
      exact (e _).property
    · change x ∈ pairs I P n at hx
      change y ∈ pairs I P n at hy
      simp only [f,dite_eq_left hx,dite_eq_left hy] at eq
      exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  choose f hf using h
  let b (i m : ℕ) := Nat.log 16 (i*m)
  let q (i m : ℕ) := f (b i m) (i,m)
  have hm {i m : ℕ} (hI : i ∈ I) (hi' : 0 < i) (hm : Supported P m) :
      (i,m) ∈ pairs I P (b i m) :=
    mem_pairs.mpr ⟨hI,hi',hm,(Nat.lt_pow_succ_log_self (by decide : 1 < 16) (i*m)).le⟩
  refine ⟨16^(d+1),q,by positivity,?_,?_⟩
  · intro i hI hi' m hs
    have hp' := (hf _).1 _ (hm hI hi' hs)
    refine ⟨⟨_,hp'⟩,(hp.window _ _ hp').2.2.2.trans ?_⟩
    rw [Nat.add_assoc,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos hi' hs.1).ne')
  · intro i hI hi' m hs i' hI' hi'' m' hs' he
    have hx := hm hI hi' hs
    have hy := hm hI' hi'' hs'
    have hp1 : q i m ∈ P (b i m + d) := (hf _).1 _ hx
    have hp2 : q i' m' ∈ P (b i' m' + d) := (hf _).1 _ hy
    rw [he] at hp1
    have hbe := Nat.add_right_cancel (hp.unique hp1 hp2)
    unfold q at he
    rw [hbe] at he hx
    exact Prod.mk.inj ((hf _).2 hx hy he)

end PrimitiveGrowth.Sparse

end
