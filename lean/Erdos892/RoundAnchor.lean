module

public import Erdos892.SparseClosure
public import Erdos892.Horizon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the error and treating the left endpoint

Reserved primes already give a primitive set with sufficiently many
members for the error at every scale, except for a bounded initial range.
A squarefree encoding and two odd square labels make room for 2.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

def anchorCost : ℕ := 7 ^ 2 * 16384

theorem anchorCost_pos : 0 < anchorCost := by decide

theorem odd_code :
    ∃ F : ℕ → ℕ,
      (∀ n, 0 < n → 2 < F n ∧ ¬2 ∣ F n ∧ F n ≤ anchorCost * n) ∧
      ∀ m n, 0 < m → 0 < n → F m ∣ F n → m ∣ n := by
  obtain ⟨f,hf,hr⟩ := squarefree_encoding
  have h : ∀ n : ℕ, ∃ a b : ℕ, 0 < n →
      1 ≤ a ∧ a ≤ 2 ∧ PeakLP.usable b ∧ a*b = f n := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨hl,_,hs⟩ := hf n hn
      obtain ⟨a,b,ha⟩ := PeakLP.strip_two ((Nat.zero_le _).trans_lt hl) hs
      exact ⟨a,b,fun _ => ha⟩
    · exact ⟨1,1,fun h => (hn h).elim⟩
  choose a b ha using h
  let t (n : ℕ) := 3 + 2 * a n
  have ht {n : ℕ} (hn : 0 < n) : 4 < t n ∧ t n ≤ 7 := by
    obtain ⟨hl,hu,_⟩ := ha n hn
    unfold t
    omega
  refine ⟨fun n => t n ^ 2 * b n,?_,?_⟩
  · intro n hn
    obtain ⟨hap,_,hb,he⟩ := ha n hn
    obtain ⟨hl,hu⟩ := ht hn
    have hbn := hb.1
    refine ⟨?_,?_,?_⟩
    · exact (show 2 < t n ^ 2 by nlinarith).trans_le (Nat.le_mul_of_pos_right _ hbn)
    · intro hd
      have hno : ¬2 ∣ t n := by unfold t;omega
      exact hno (Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp hd).resolve_right hb.2.2))
    · have hle : b n ≤ 16384 * n :=
        (Nat.le_mul_of_pos_left _ hap).trans (he.le.trans (hf n hn).2.1)
      rw [anchorCost,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hu _) hle
  · intro m n hm hn hd
    obtain ⟨_,_,_,hem⟩ := ha m hm
    obtain ⟨_,_,hb,hen⟩ := ha n hn
    have hm' : 0 < t m := Nat.zero_lt_of_lt (ht hm).1
    have hn' : 0 < t n := Nat.zero_lt_of_lt (ht hn).1
    have hte : t m = t n :=
      (interval_labels 4).2 _ ⟨(ht hm).1,(ht hm).2.trans (by decide)⟩
        _ ⟨(ht hn).1,(ht hn).2.trans (by decide)⟩ (square_label hm' hn' hb.2.1 hd)
    have he : a m = a n := by unfold t at hte;omega
    change t m ^ 2 * b m ∣ t n ^ 2 * b n at hd
    rw [hte] at hd
    apply hr m n hm hn
    rw [← hem,← hen,he]
    exact Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hn')).mp hd)

theorem anchor {A : Set ℕ} (h : Primitive A) :
    ∃ B : Set ℕ, Primitive B ∧ 2 ∈ B ∧
      ∀ x, (trunc A x).card ≤ (trunc B (anchorCost * x)).card := by
  obtain ⟨F,hf,hr⟩ := odd_code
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
  refine ⟨B,hB,Or.inl rfl,card_of_map (f := F) hB ?_ ?_⟩
  · exact fun n hn => ⟨Or.inr ⟨n,hn,rfl⟩,(hf _ (h.1 _ hn)).2.2⟩
  · exact fun _ hm _ hn he => hj hm hn (dvd_of_eq he)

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
  let W := anchorCost * cost 4
  have hw : 0 < W := Nat.mul_pos anchorCost_pos (cost_pos (by decide))
  let T := W * D
  have ht : 0 < T := Nat.mul_pos hw hD
  obtain ⟨b,hb,hr⟩ := h T ht
  obtain ⟨C,hc,hl⟩ := loss_cover T ht
  let u := b * (1 + 2*C)
  have hu : 0 < u := by unfold u;positivity
  refine ⟨1/u,one_div_pos.mpr hu,fun f z hp => ?_⟩
  obtain ⟨A,ha,hA⟩ := hr f z hp
  obtain ⟨B,hB,h1,h2⟩ := merge ha primeSet_primitive
  obtain ⟨S,hS,hs,h3⟩ := anchor hB
  refine ⟨S,hS,fun X hx => ?_⟩
  let y := D * X / T
  have he : W*y ≤ X := by
    unfold y T
    rw [Nat.mul_comm D, Nat.mul_div_mul_right _ _ hD]
    exact Nat.mul_div_le _ _
  have hsub := card_le_card (trunc_mono S he)
  change (trunc S (anchorCost * cost 4 * y)).card ≤ (trunc S X).card at hsub
  rw [mul_assoc] at hsub
  have hB' := (h3 (cost 4*y)).trans hsub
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
  refine ⟨cost (2*m)*2,Nat.mul_pos (cost_pos (by omega)) (by decide),fun f z hp => ?_⟩
  obtain ⟨A,ha,hA⟩ := hr f z hp
  obtain ⟨B,hB,hb⟩ := amplify ha m
  refine ⟨B,hB,fun X hx => ?_⟩
  have hsum : ∑ n ∈ Icc 1 X, f n ≤ ∑ n ∈ Icc 1 (1 * (2*X)), f n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
      (fun _ hn _ => hp.nonneg (mem_Icc.mp hn).1)
  have hpos : 0 ≤ ∑ n ∈ Icc 1 X, f n := sum_nonneg fun _ hn => hp.nonneg (mem_Icc.mp hn).1
  rw [mul_assoc (cost _)]
  calc
    _ ≤ ((m:ℝ) * c) * ∑ n ∈ Icc 1 X, f n := mul_le_mul_of_nonneg_right hle hpos
    _ ≤ (m:ℝ) * (trunc A (2*X)).card := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsum hc.le).trans
          (hA _ (by omega))) hmp.le
    _ ≤ _ := by exact_mod_cast hb (2*X)

end PrimitiveGrowth.Sparse

end
