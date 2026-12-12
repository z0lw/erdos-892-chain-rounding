module

import all Erdos892.PhalGemini
public import Erdos892.Classification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A primitive set with a point in every sufficiently long short interval

We mark the j-th dyadic block with its own prime and remove just the
multiples of earlier markers. The proof of the cubic logarithmic bound
uses a coarse family of primes supplied by the Phal–Gemini assignment.
-/

open Finset Erdos892

namespace PrimitiveGrowth

/-- Distinct primes around the squares. Weight (j+1)² is available among
the base tags, since it has no prime of valuation one. -/
private theorem markers :
    ∃ P : ℕ → ℕ, Function.Injective P ∧
      ∀ j : ℕ, (P j).Prime ∧ 1024 * (j+1)^2 < P j ∧ P j ≤ 16384 * (j+1)^2 := by
  classical
  have htag (j : ℕ) : ∃ γ : ℕ, ValidTag γ ∧ tagWt γ = (j+1)^2 := by
    let n := (j+1)^2
    have hn : 1 ≤ n := pow_pos (Nat.succ_pos _) _
    obtain ⟨he, hs, hd, _⟩ := canonical_triple hn
    let i : I₀ := ⟨(partSmooth n, partSqfull n, .unit), hs, hd, trivial⟩
    have heq : partSqfree n = 1 := by
      unfold partSqfree
      have h : n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 1) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        have ht := (mem_filter.mp hp).2.2
        dsimp [n] at ht
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at ht
        omega
      rw [h, prod_empty]
    rw [heq, mul_one] at he
    obtain ⟨hv, hw⟩ := validTag_base i
    refine ⟨_, hv, hw.trans ?_⟩
    simpa only [W₀, i, LayerTag.wt, mul_one] using he
  choose γ hv hw using htag
  refine ⟨fun j => tagPrime (γ j), ?_, fun j => ?_⟩
  · intro i j hij
    have h := congrArg tagWt (tagPrime_inj (hv i) (hv j) hij)
    rw [hw i, hw j] at h
    exact Nat.succ.inj ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h)
  · obtain ⟨_, hp, hl, hu⟩ := tagPrime_spec (hv j)
    rw [hw j] at hl hu
    exact ⟨hp, hl, hu⟩

private theorem marker_sum {P : ℕ → ℕ} (hl : ∀ i, 1024 * (i+1)^2 < P i)
    (j : ℕ) : ∑ i ∈ range j, (1 : ℝ) / P i ≤ 1/2 - 1 / (2*(j+1 : ℝ)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ]
    have hh : 2*(j+1)*(j+2) ≤ P j := by nlinarith [hl j]
    have hpp : 0 < P j := Nat.lt_of_le_of_lt (by omega) (hl j)
    have hreal : (2 : ℝ)*(j+1)*(j+2) ≤ P j := by exact_mod_cast hh
    have hd : 1 / (P j : ℝ) ≤ 1/(2*((j:ℝ)+1)) - 1/(2*((j:ℝ)+2)) := by
      calc
        _ ≤ 1/((2 : ℝ)*(j+1)*(j+2)) := one_div_le_one_div_of_le (by positivity) hreal
        _ = _ := by field_simp; ring
    push_cast
    rw [show (j : ℝ) + 1 + 1 = j+2 by ring]
    linarith

private def excluded (x h p : ℕ) := (Ioc x (x+h)).filter fun n => p ∣ n

private theorem excluded_card (x h p : ℕ) (hp : 0 < p) :
    ((excluded x h p).card : ℝ) ≤ (h : ℝ) * (1/(p : ℝ)) + 1 := by
  let f := fun n : ℕ => n/p
  have hinj : Set.InjOn f (excluded x h p : Set ℕ) := by
    intro m hm n hn he
    have h' : p * (m/p) = p * (n/p) := congrArg (p * ·) he
    rwa [Nat.mul_div_cancel' (mem_filter.mp hm).2, Nat.mul_div_cancel' (mem_filter.mp hn).2] at h'
  have hsub : (excluded x h p).image f ⊆ Ioc (x/p) ((x+h)/p) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have hlt : x / p < n / p := (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [Nat.div_mul_cancel (mem_filter.mp hn).2]
      exact hlo)
    exact mem_Ioc.mpr ⟨hlt, Nat.div_le_div_right hhi⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Ioc] at hc
  have hx : x/p ≤ (x+h)/p := Nat.div_le_div_right (by omega)
  have hle : (excluded x h p).card + x/p ≤ (x+h)/p := by omega
  have ht := Nat.mul_le_mul_right p hle
  have hupper := Nat.div_mul_le_self (x+h) p
  have hrem := Nat.mod_lt x hp
  have hdecomp := Nat.mod_add_div x p
  have hdiff : (excluded x h p).card * p ≤ h + p := by nlinarith
  rw [← mul_div_assoc, mul_one, ← div_self (show (p:ℝ) ≠ 0 by positivity), ← add_div]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr (by exact_mod_cast hdiff)

private theorem free_multiplier {P : ℕ → ℕ} (hl : ∀ i, 1024 * (i+1)^2 < P i)
    (j x : ℕ) :
    ∃ m, x < m ∧ m ≤ x + 4*(j+1) ∧ ∀ i, i < j → ¬ P i ∣ m := by
  classical
  let h := 4*(j+1)
  let U := (range j).biUnion fun i => excluded x h (P i)
  have hU : (U.card : ℝ) ≤ ∑ i ∈ range j, ((excluded x h (P i)).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := range j) (t := fun i => excluded x h (P i)))
  have hle : (U.card : ℝ) ≤ (h : ℝ) * (1/2) + j := by
    refine hU.trans ((sum_le_sum fun i _ =>
      excluded_card x h (P i) (lt_of_le_of_lt (Nat.zero_le _) (hl i))).trans ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hh := (marker_sum hl j).trans (sub_le_self _ (by positivity))
    exact add_le_add_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) _
  have hlt : U.card < (Ioc x (x+h)).card := by
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
    have : (U.card : ℝ) < h := by
      dsimp [h] at hle ⊢
      push_cast at hle ⊢
      linarith
    exact_mod_cast this
  obtain ⟨m, hm, hnm⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨m, (mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2, fun i hi hd => ?_⟩
  exact hnm (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hm, hd⟩⟩)

private def family (P : ℕ → ℕ) : Set ℕ :=
  {n | ∃ j : ℕ, 2^j < n ∧ n ≤ 2^(j+1) ∧ P j ∣ n ∧ ∀ i, i < j → ¬ P i ∣ n}

private theorem family_primitive (P : ℕ → ℕ) : Primitive (family P) := by
  constructor
  · rintro m ⟨j, hm, -⟩
    exact (Nat.zero_le _).trans_lt hm
  · rintro m ⟨i, hm, hm', hmi, -⟩ n ⟨j, hn, hn', -, hh⟩ hd
    have hn0 := (Nat.zero_le _).trans_lt hn
    rcases lt_trichotomy i j with h | h | h
    · exact (hh i h (hmi.trans hd)).elim
    · subst i
      have h2 : n < 2 * m := calc
        n ≤ 2^(j+1) := hn'
        _ = 2 * 2^j := by rw [pow_succ, mul_comm]
        _ < _ := Nat.mul_lt_mul_of_pos_left hm (by decide)
      exact (Nat.eq_of_dvd_of_lt_two_mul hn0.ne' hd h2).symm
    · have h1 : 2^(j+1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) h
      exact (hm.not_ge ((Nat.le_of_dvd hn0 hd).trans (hn'.trans h1))).elim

private theorem marked_in_interval {P : ℕ → ℕ} (hinj : Function.Injective P)
    (hp : ∀ j, (P j).Prime ∧ 1024*(j+1)^2 < P j ∧ P j ≤ 16384*(j+1)^2)
    (j x : ℕ) (hx : 2^j ≤ x) (hb : x + 65536*(j+1)^3 ≤ 2^(j+1)) :
    ∃ m ∈ family P, x < m ∧ m ≤ x + 65536*(j+1)^3 := by
  obtain ⟨r, hr, hr', hrfree⟩ := free_multiplier (P := P)
    (fun i => (hp i).2.1) j (x / P j)
  have hlow : x < P j * r := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (hp j).1.pos).mp hr
  have hhigh : P j * r ≤ x + 65536*(j+1)^3 := calc
    _ ≤ P j * (x / P j + 4*(j+1)) := Nat.mul_le_mul_left _ hr'
    _ = P j * (x / P j) + P j * (4*(j+1)) := by rw [mul_add]
    _ ≤ x + 16384*(j+1)^2 * (4*(j+1)) :=
      Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_right _ (hp j).2.2)
    _ = _ := by ring
  refine ⟨P j * r, ⟨j, hx.trans_lt hlow, hhigh.trans hb, dvd_mul_right _ _, ?_⟩,
    hlow, hhigh⟩
  intro i hi hd
  have hdiv := ((hp i).1.dvd_mul.mp hd).resolve_right (hrfree i hi)
  have he := ((hp j).1.dvd_iff_eq (hp i).1.ne_one).mp hdiv
  exact (Nat.ne_of_lt hi) (hinj he.symm)

private theorem cube_bound (j : ℕ) (hj : 64 ≤ j) : 65536*(j+1)^3 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    have h : (j+1+1)^3 ≤ (j+1)^3*2 := by
      nlinarith [Nat.mul_le_mul_right (j^2) hj, Nat.mul_le_mul_right j hj]
    exact (Nat.mul_le_mul_left 65536 h).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih)

/-- A primitive set meeting every interval (x, x + 131072 (j+2)^3]
when 2^j ≤ x ≤ 2^(j+1) and j ≥ 64. This is a bound for *every* x,
including x just short of the end of its dyadic block. -/
public theorem short_intervals :
    ∃ A : Set ℕ, Primitive A ∧ ∀ j : ℕ, 64 ≤ j → ∀ x : ℕ, 2^j ≤ x → x ≤ 2^(j+1) →
      ∃ m ∈ A, x < m ∧ m ≤ x + 131072*(j+2)^3 := by
  obtain ⟨P, hi, hp⟩ := markers
  refine ⟨family P, family_primitive P, fun j hj x hlo hhi => ?_⟩
  have hc : 65536*(j+1)^3 ≤ 65536*(j+2)^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  by_cases h : x + 65536*(j+1)^3 ≤ 2^(j+1)
  · obtain ⟨m, hm, hl, hu⟩ := marked_in_interval hi hp j x hlo h
    exact ⟨m, hm, hl, by omega⟩
  · have hb : 2^(j+1) + 65536*(j+1+1)^3 ≤ 2^(j+1+1) := by
      rw [pow_succ 2 (j+1)]
      have ht := cube_bound (j+1) (by omega)
      omega
    obtain ⟨m, hm, hl, hu⟩ := marked_in_interval hi hp (j+1) _ le_rfl hb
    change m ≤ 2^(j+1) + 65536*(j+2)^3 at hu
    exact ⟨m, hm, hhi.trans_lt hl, by omega⟩

end PrimitiveGrowth
