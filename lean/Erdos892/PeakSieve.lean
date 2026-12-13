module

public import Erdos892.Periods
import all Erdos892.Periods
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An elementary sieve for the linear peak criterion

The density of integers coprime to B! is at most 1 / H(B). We prove
this by counting disjoint dilates over complete periods. We then discard
integers without a divisor of the desired size. No prime asymptotics enter.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.PeakLP

noncomputable def H (B : ℕ) : ℝ := ∑ k ∈ Icc 1 B, 1 / (k : ℝ)

theorem H_nonneg (B : ℕ) : 0 ≤ H B :=
  sum_nonneg fun _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)

theorem H_mono : Monotone H := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
    fun _ _ _ => one_div_nonneg.mpr (Nat.cast_nonneg _)

theorem H_ge_one {B : ℕ} (h : 0 < B) : 1 ≤ H B := by
  simpa [H] using H_mono (show 1 ≤ B from h)

theorem H_double {a : ℕ} (ha : 1 ≤ a) :
    H a + 1/2 ≤ H (2*a) ∧ H (2*a) ≤ H a + 1 := by
  have eq : Icc 1 a ∪ Ioc a (2*a) = Icc 1 (2*a) := by
    ext k
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 a) (Ioc a (2*a)) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    exact (mem_Ioc.mp hk').1.not_ge (mem_Icc.mp hk).2
  have div : H (2*a) = H a + ∑ k ∈ Ioc a (2*a), 1/(k:ℝ) := by
    unfold H
    rw [← eq, sum_union dis]
  have cnt : (Ioc a (2*a)).card = a := by rw [Nat.card_Ioc]; omega
  have pa : (0:ℝ) < a := by exact_mod_cast ha
  rw [div]
  constructor
  · refine add_le_add (le_refl _) ?_
    calc
      _ = ∑ _k ∈ Ioc a (2*a), (1:ℝ)/(2*a) := by
        rw [sum_const, cnt, nsmul_eq_mul]; field_simp
      _ ≤ _ := sum_le_sum fun k hk =>
        one_div_le_one_div_of_le (by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp hk).1)
          (by exact_mod_cast (mem_Ioc.mp hk).2)
  · refine add_le_add (le_refl _) ?_
    calc
      _ ≤ ∑ _k ∈ Ioc a (2*a), (1:ℝ)/a := sum_le_sum fun k hk =>
        one_div_le_one_div_of_le pa (by exact_mod_cast (mem_Ioc.mp hk).1.le)
      _ = 1 := by rw [sum_const, cnt, nsmul_eq_mul]; field_simp

theorem H_dyadic (s : ℕ) :
    1 + (s:ℝ)/2 ≤ H (2^s) ∧ H (2^s) ≤ 1 + (s:ℝ) := by
  induction s with
  | zero => simp [H]
  | succ s ih =>
    have h := H_double (show 1 ≤ (2:ℕ)^s from Nat.one_le_pow _ _ (by decide))
    rw [pow_succ', Nat.cast_succ]
    constructor <;> linarith

def rough (B x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => Nat.Coprime B.factorial n

def bit (B i : ℕ) : ℕ := if Nat.Coprime B.factorial i then 1 else 0

theorem bit_period (B i : ℕ) : bit B (i+B.factorial) = bit B i := by
  simp [bit, Nat.coprime_add_self_right]

theorem rough_hits (B x : ℕ) :
    (rough B x).card = RankLabels.hits (bit B) 1 x := by
  have e : Icc 1 x = Ico 1 (x+1) := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  have t : (∑ i ∈ Icc 1 x, bit B i) = (rough B x).card := by
    simp only [bit, rough, sum_boole, Nat.cast_id]
  rw [← t, e, sum_Ico_eq_sum_range]
  simp [RankLabels.hits]

noncomputable def rate (B : ℕ) : ℝ := ((rough B B.factorial).card : ℝ) / B.factorial

theorem rate_nonneg (B : ℕ) : 0 ≤ rate B :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rough_bound (B x : ℕ) :
    ((rough B x).card : ℝ) ≤ rate B * x + B.factorial := by
  have h := (RankLabels.periodic_interval (Nat.factorial_pos B)
    (fun i => show bit B i ≤ 1 by unfold bit; split <;> decide) (bit_period B) 1 x).2
  unfold rate
  rw [rough_hits, rough_hits, RankLabels.cycle (bit_period B) 1]
  exact h

theorem rough_multiple (B k : ℕ) :
    ((rough B (k*B.factorial)).card : ℝ) = rate B * (k*B.factorial : ℕ) := by
  have hp : (0:ℝ) < B.factorial := by exact_mod_cast Nat.factorial_pos B
  unfold rate
  rw [rough_hits, rough_hits, RankLabels.cycles (bit_period B) 1 k,
      RankLabels.cycle (bit_period B) 1]
  push_cast
  field_simp

/-- The complete periods make the sum of the densities of disjoint dilates
    k times the rough integers, 1 ≤ k ≤ B, exact. -/
theorem rate_H (B : ℕ) : rate B * H B ≤ 1 := by
  let P := B.factorial
  let X := P*P
  have hP : 0 < P := Nat.factorial_pos B
  have hX : (0:ℝ) < X := by exact_mod_cast Nat.mul_pos hP hP
  have hraw : ∑ k ∈ Icc 1 B, (rough B (X/k)).card ≤ X := by
    rw [← card_sigma]
    suffices #((Icc 1 B).sigma fun k => rough B (X/k)) ≤ #(Icc 1 X) by
      simpa [Nat.card_Icc] using this
    apply card_le_card_of_injOn (fun z : (_ : ℕ) × ℕ => z.fst * z.snd)
    · rintro ⟨k,m⟩ h
      obtain ⟨hk,hm⟩ := mem_sigma.mp h
      have hp : 0 < k := (mem_Icc.mp hk).1
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hm).1
      have he : m*k ≤ X := (Nat.le_div_iff_mul_le hp).mp h2
      rw [mul_comm] at he
      exact mem_Icc.mpr ⟨Nat.mul_pos hp h1, he⟩
    · rintro ⟨k,m⟩ hk ⟨j,n⟩ hj (e : k*m = j*n)
      obtain ⟨hk,hm⟩ := mem_sigma.mp hk
      obtain ⟨hj,hn⟩ := mem_sigma.mp hj
      obtain ⟨hkp,hkb⟩ := mem_Icc.mp hk
      obtain ⟨hjp,hjb⟩ := mem_Icc.mp hj
      have hkn := (mem_filter.mp hn).2.of_dvd_left (Nat.dvd_factorial hkp hkb)
      have hjm := (mem_filter.mp hm).2.of_dvd_left (Nat.dvd_factorial hjp hjb)
      have e₁ : k = j := Nat.dvd_antisymm
        (hkn.dvd_of_dvd_mul_right (e ▸ dvd_mul_right k m))
        (hjm.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right j n))
      subst j
      obtain rfl := Nat.mul_left_cancel hkp e
      rfl
  have hr : ∑ k ∈ Icc 1 B, ((rough B (X/k)).card : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast hraw
  apply le_of_mul_le_mul_right _ hX
  rw [one_mul]
  refine le_trans (le_of_eq ?_) hr
  unfold H
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkP : k ∣ P := Nat.dvd_factorial (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  have hm : X/k = P/k * P := by
    change P*P/k = _
    rw [Nat.mul_div_assoc _ hkP, mul_comm]
  have he : ((rough B (X/k)).card : ℝ) = rate B * ((X/k : ℕ) : ℝ) := by
    rw [hm]
    exact rough_multiple B (P/k)
  rw [he, Nat.cast_div_charZero (hkP.trans (dvd_mul_right P P))]
  ring

/-- The exceptional integers have no divisor between D and D*B. -/
def misses (D B X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => ∀ t ∈ Icc D (D*B), ¬ t ∣ n

theorem missing_factor {D B X n : ℕ} (hD : 1 < D) (hn : n ∈ misses D B X) :
    ∃ t ∈ Icc 1 D, ∃ m ∈ rough B (X/t), t*m = n := by
  obtain ⟨hx,avoid⟩ := mem_filter.mp hn
  obtain ⟨hn,hx⟩ := mem_Icc.mp hx
  let S := (Ico 1 D).filter fun d => d ∣ n
  have hs : S.Nonempty :=
    ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,hD⟩, one_dvd _⟩⟩
  let t := S.max' hs
  have ht : t ∈ S := max'_mem _ hs
  obtain ⟨hi,hd⟩ := mem_filter.mp ht
  obtain ⟨hp,hu⟩ := mem_Ico.mp hi
  obtain ⟨m,he⟩ := hd
  rw [he] at hn hx
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  refine ⟨t,mem_Icc.mpr ⟨hp,hu.le⟩,m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,?_⟩,?_⟩,he.symm⟩
  · exact (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm m t).le.trans hx)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p,hpr,hd⟩ := Nat.exists_prime_and_dvd hne
  have hb : p ≤ B := hpr.dvd_factorial.mp (hd.trans (Nat.gcd_dvd_left _ _))
  have hdv : t*p ∣ t*m := Nat.mul_dvd_mul_left t (hd.trans (Nat.gcd_dvd_right _ _))
  rw [← he] at hdv
  have ht' : t < t*p := by
    simpa using Nat.mul_lt_mul_of_pos_left hpr.one_lt hp
  by_cases h : D ≤ t*p
  · exact avoid _ (mem_Icc.mpr ⟨h,Nat.mul_le_mul hu.le hb⟩) hdv
  have hi : t*p ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.trans ht'.le,not_le.mp h⟩,hdv⟩
  exact ht'.not_ge (le_max' S _ hi)

theorem misses_bound {D : ℕ} (hD : 1 < D) (B X : ℕ) :
    ((misses D B X).card : ℝ) ≤ rate B * H D * X + (D:ℝ) * B.factorial := by
  let E (t : ℕ) := (rough B (X/t)).image (t * ·)
  have hs : misses D B X ⊆ (Icc 1 D).biUnion E := by
    intro n hn
    obtain ⟨t,ht,m,hm,h⟩ := missing_factor hD hn
    exact mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨m,hm,h⟩⟩
  have h : (misses D B X).card ≤ ∑ t ∈ Icc 1 D, (rough B (X/t)).card :=
    (card_le_card hs).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ => card_image_le))
  calc
    _ ≤ ∑ t ∈ Icc 1 D, ((rough B (X/t)).card : ℝ) := by exact_mod_cast h
    _ ≤ ∑ t ∈ Icc 1 D, (rate B * ((X:ℝ)/t) + B.factorial) := by
      exact sum_le_sum fun t _ => (rough_bound B _).trans
        (add_le_add (mul_le_mul_of_nonneg_left Nat.cast_div_le (rate_nonneg B)) le_rfl)
    _ = _ := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, H, mul_sum, sum_mul]
      congr 1
      exact sum_congr rfl fun t _ => by ring

end PrimitiveGrowth.PeakLP
