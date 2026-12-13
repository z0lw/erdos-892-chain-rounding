module

public import Erdos892.OddReserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the error and treating the left endpoint

Reserved primes already give a primitive set with sufficiently many
members for the error at every scale, except for a bounded initial range.
Encoding powers of two separately makes room for the anchor 2.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

theorem cap_grow (k s : ℕ) : cap (k+s) ≤ (16:ℝ)^s * cap k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact (cap_upper _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

def primeSet : Set ℕ := {p | p.Prime}

theorem primeSet_primitive : Primitive primeSet :=
  ⟨fun _ hp => Nat.Prime.pos hp,
   fun _ hp _ hq hd => ((Nat.Prime.dvd_iff_eq hq (Nat.Prime.ne_one hp)).mp hd).symm⟩

theorem nat_le_pow16 (s : ℕ) : s ≤ (16:ℕ)^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ]
    have : 0 < (16:ℕ)^s := by positivity
    omega

theorem loss_cover (T : ℕ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, loss X ≤ C * (((trunc primeSet (X/T)).card : ℝ) + 1) := by
  obtain ⟨P,hp⟩ := reserve_exists
  let c := cap (T+33)
  let a := (16:ℝ)^(T+1) * 16
  have hc : 0 < c := cap_pos _
  have ha : 0 < a := by unfold a;positivity
  refine ⟨c+a,by positivity,fun X => ?_⟩
  let n := Nat.log 16 X
  let u := ((trunc primeSet (X/T)).card:ℝ)
  have hu : 0 ≤ u := Nat.cast_nonneg _
  change cap n ≤ (c+a)*(u+1)
  by_cases h : n ≤ T+33
  · have hle : cap n ≤ c := cap_mono h
    nlinarith
  have hx : 0 < X := by
    by_contra! he
    have : n = 0 := by unfold n;rw [Nat.eq_zero_of_le_zero he];simp
    omega
  let k := n - (T+1)
  have hkn : k + (T+1) = n := by unfold k;omega
  have hkl : 32 ≤ k := by unfold k;omega
  have hw : 16^(k+1) ≤ X/T := by
    rw [Nat.le_div_iff_mul_le hT]
    calc
      16^(k+1)*T ≤ 16^(k+1)*16^T := Nat.mul_le_mul_left _ (nat_le_pow16 T)
      _ = 16^n := by rw [← pow_add,show k+1+T=n by omega]
      _ ≤ X := Nat.pow_log_le_self _ hx.ne'
  have hsub : P k ⊆ trunc primeSet (X/T) := by
    intro p hpk
    obtain ⟨_,hpr,_,hpu⟩ := hp.window k p hpk
    exact mem_trunc.mpr ⟨⟨hpr.pos,hpu.trans hw⟩,hpr⟩
  have hpc : cap k / 16 ≤ u :=
    (hp.min _ hkl).trans ((Nat.cast_le (α := ℝ)).mpr (card_le_card hsub))
  have hk : cap k ≤ 16 * u := by linarith
  calc
    cap n = cap (k+(T+1)) := by rw [hkn]
    _ ≤ 16^(T+1) * cap k := cap_grow _ _
    _ ≤ a*u := by
      unfold a
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ _ := by nlinarith

/-- Scale contraction and simultaneous rounding. -/
theorem Rounds.contract (h : Rounds Set.univ) (D : ℕ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ f z : ℕ → ℝ, PeakLP.Plan f z →
      ∃ A : Set ℕ, Primitive A ∧ ∀ X : ℕ, 2 ≤ X →
        c * ∑ n ∈ Icc 1 (D*X), f n ≤ (trunc A X).card := by
  obtain ⟨J,hJ,hjoin⟩ := join_pair
  obtain ⟨R,hR,hanchor⟩ := anchor
  let W := R * J
  have hw : 0 < W := Nat.mul_pos hR hJ
  let T := W * D
  have ht : 0 < T := Nat.mul_pos hw hD
  obtain ⟨b,hb,hr⟩ := h T ht
  obtain ⟨C,hc,hl⟩ := loss_cover T ht
  let u := b * (1 + 2*C)
  have hu : 0 < u := by unfold u;positivity
  refine ⟨1/u,one_div_pos.mpr hu,fun f z hp => ?_⟩
  obtain ⟨A,ha,hA⟩ := hr f z hp
  obtain ⟨B,hB,h1,h2⟩ := hjoin A primeSet ha primeSet_primitive
  obtain ⟨S,hS,hs,h3⟩ := hanchor B hB
  refine ⟨S,hS,fun X hx => ?_⟩
  let y := D * X / T
  have he : W*y ≤ X := by
    unfold y T
    rw [Nat.mul_comm D, Nat.mul_div_mul_right _ _ hD]
    exact Nat.mul_div_le _ _
  have hsub := card_le_card (trunc_mono S he)
  change (trunc S (R * J * y)).card ≤ (trunc S X).card at hsub
  rw [mul_assoc] at hsub
  have hB' := (h3 (J*y)).trans hsub
  have hA' := (Nat.cast_le (α := ℝ)).mpr ((h1 y).trans hB')
  have hp' := (Nat.cast_le (α := ℝ)).mpr ((h2 y).trans hB')
  have hs' : (1:ℝ) ≤ (trunc S X).card := by
    have hpos : 1 ≤ (trunc S X).card := card_pos.mpr ⟨2,mem_trunc.mpr ⟨⟨by decide,hx⟩,hs⟩⟩
    exact_mod_cast hpos
  have hL : loss (D*X) ≤ C * (2 * (trunc S X).card) := by
    refine (hl _).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    change ((trunc primeSet y).card:ℝ) + 1 ≤ _
    linarith
  have heq : trunc Set.univ (D*X) = Icc 1 (D*X) := by
    ext n
    simp only [mem_trunc,mem_Icc,Set.mem_univ,and_true]
  rw [one_div,inv_mul_le_iff₀ hu,← heq]
  refine (hA _).trans ?_
  unfold u
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.le
  change ((trunc A y).card:ℝ) + loss (D*X) ≤ _
  linarith

/-- Amplification with no vertical loss. The same factor of enlargement
works for every plan, including plans with very small average weight. -/
theorem Rounds.expand (h : Rounds Set.univ) (K : ℝ) (hK : 0 < K) :
    ∃ D : ℕ, 0 < D ∧ ∀ f z : ℕ → ℝ, PeakLP.Plan f z →
      ∃ A : Set ℕ, Primitive A ∧ ∀ X : ℕ, 0 < X →
        K * ∑ n ∈ Icc 1 X, f n ≤ (trunc A (D*X)).card := by
  obtain ⟨c,hc,hr⟩ := h.contract 1 (by decide)
  obtain ⟨m,hm⟩ := exists_nat_gt (K/c)
  have hmp : (0:ℝ) < m := (div_pos hK hc).trans hm
  have hm' : 0 < m := by exact_mod_cast hmp
  have hle := ((div_lt_iff₀ hc).mp hm).le
  obtain ⟨J,hJ,hrep⟩ := repeat_set m hm'
  refine ⟨J*2,Nat.mul_pos hJ (by decide),fun f z hp => ?_⟩
  obtain ⟨A,ha,hA⟩ := hr f z hp
  obtain ⟨B,hB,hb⟩ := hrep A ha
  refine ⟨B,hB,fun X hx => ?_⟩
  have hsum : ∑ n ∈ Icc 1 X, f n ≤ ∑ n ∈ Icc 1 (1 * (2*X)), f n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
      (fun _ hn _ => hp.nonneg (mem_Icc.mp hn).1)
  have hpos : 0 ≤ ∑ n ∈ Icc 1 X, f n := sum_nonneg fun _ hn => hp.nonneg (mem_Icc.mp hn).1
  rw [mul_assoc J]
  calc
    _ ≤ ((m:ℝ) * c) * ∑ n ∈ Icc 1 X, f n := mul_le_mul_of_nonneg_right hle hpos
    _ ≤ (m:ℝ) * (trunc A (2*X)).card := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum hc.le).trans
          (hA _ (by omega))) hmp.le
    _ ≤ _ := by exact_mod_cast hb (2*X)

end PrimitiveGrowth.Sparse

end
