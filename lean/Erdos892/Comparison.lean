module

public import Erdos892.Horizon
public import Erdos892.Numbers
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Comparison with the least finite dilation

The constants go in opposite directions. Doubling and truncating costs
a factor 2 in size and 4 in counts. Moving to the interior costs
another factor four in counts. This gives the exponent 1 + 2·4 = 9.
Amplifying by ceil(1/r) costs at most 2^18/r² in size.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

/-- A dilation D that works on the first l+1 deadlines. -/
def Reaches (b : ℕ → ℕ) (l D : ℕ) : Prop :=
  0 < D ∧ ∃ A : Set ℕ, Primitive A ∧ ∀ i ≤ l, i + 1 ≤ (trunc A (D * b i)).card

theorem reaches_mono {b : ℕ → ℕ} {l D K : ℕ} (h : Reaches b l D) (hDK : D ≤ K) :
    Reaches b l K := by
  obtain ⟨hd, A, hA, ha⟩ := h
  exact ⟨hd.trans_le hDK, A, hA, fun i hi =>
    (ha i hi).trans (card_le_card (trunc_mono A (Nat.mul_le_mul_right _ hDK)))⟩

theorem reaches_exists {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) (l : ℕ) :
    ∃ D, Reaches b l D := by
  let h := l + 1
  refine ⟨2 * h, Nat.mul_pos (by decide) (Nat.succ_pos _), _, interval_labels h,
    fun i hi => ?_⟩
  have hle : 2 * h ≤ 2 * h * b i := Nat.le_mul_of_pos_right _ (hp i)
  exact (Nat.succ_le_succ hi).trans ((interval_count h).symm.le.trans
    (card_le_card (trunc_mono _ hle)))

/-- The least integer dilation for a finite prefix. -/
noncomputable def best (b : ℕ → ℕ) (l : ℕ) : ℕ := sInf {D : ℕ | Reaches b l D}

theorem best_reaches {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) (l : ℕ) :
    Reaches b l (best b l) :=
  Nat.sInf_mem (s := {D : ℕ | Reaches b l D}) (reaches_exists hp l)

theorem best_le {b : ℕ → ℕ} {l D : ℕ} (h : Reaches b l D) : best b l ≤ D :=
  Nat.sInf_le (s := {K : ℕ | Reaches b l K}) h

private theorem cap_scale {n h D : ℕ} (hn : 0 < n) :
    min (min D h * n) h = min (D * n) h := by
  rcases le_total D h with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle, min_eq_right (Nat.le_mul_of_pos_right _ hn),
      min_eq_right (hle.trans (Nat.le_mul_of_pos_right _ hn))]

/-- Any actual finite dilation supplies a strictly fractional table. -/
theorem trial_of_reaches {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) {l D : ℕ}
    (h : Reaches b l D) :
    1 / ((2 : ℝ) ^ 9 * D) ≤ growthNumber b l := by
  obtain ⟨hd, A, hA, ha⟩ := h
  let d := min (2 * D) (l + 1)
  let r : ℝ := 1 / 16
  have hdd : d ∈ Icc 1 (l + 1) :=
    mem_Icc.mpr ⟨lt_min (Nat.mul_pos (by decide) hd) (Nat.succ_pos _),
      min_le_right _ _⟩
  have hdR : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have ht : 1 / ((2 : ℝ) ^ 9 * D) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨B, hB, hb⟩ := cap_horizon hA (l + 1) (Nat.succ_pos _)
  obtain ⟨v, hv, hvb⟩ := row_of_primitive hB (Nat.succ_pos l)
  refine le_level (by positivity) ht ⟨d, hdd, r, by norm_num [r], by norm_num [r],
    ?_, v, hv, ?_⟩
  · have h1 : d ≤ 2 * D := min_le_left _ _
    have h2 : (d : ℝ) ≤ 2 * D := by exact_mod_cast h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    dsimp [r]
    linarith
  · intro i hi
    have he : min (d * b i) (l + 1) = min (2 * (D * b i)) (l + 1) := by
      rw [← mul_assoc]
      exact cap_scale (hp i)
    have hq : i + 1 ≤ 4 * (trunc B (min (d * b i) (l + 1))).card := by
      rw [he]
      exact (le_min (Nat.succ_le_succ hi) (ha i hi)).trans (hb _)
    have hpos : 0 < (trunc B (min (d * b i) (l + 1))).card := by omega
    have hreal : (i : ℝ) + 1 ≤ 4 * ((trunc B (min (d * b i) (l + 1))).card : ℝ) :=
      by exact_mod_cast hq
    refine le_trans ?_ (hvb _ (min_le_right _ _) hpos)
    dsimp [r]
    linarith

/-- Choose an integral multiplicity with 1 ≤ m r ≤ 2. -/
theorem choose_copies {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ 1 ≤ (m : ℝ) * r ∧ (m : ℝ) * r ≤ 2 := by
  let m := ⌈1 / r⌉₊
  have hp := one_div_pos.mpr hr
  have hl : (1 : ℝ) ≤ m * r := (div_le_iff₀ hr).mp (Nat.le_ceil (1 / r))
  have hh : (m : ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one hp.le
  have him := mul_lt_mul_of_pos_right hh hr
  rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at him
  exact ⟨m, Nat.ceil_pos.mpr hp, hl, him.le.trans (by linarith)⟩

theorem copies_cost {m d : ℕ} {r t : ℝ} (hr : 0 < r) (hm : (m : ℝ) * r ≤ 2)
    (ht : t * d ≤ r ^ 2) : ((cost (2 * m) * d : ℕ) : ℝ) * t ≤ 262144 := by
  have hmr : ((m : ℝ) * r) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm 2
  have hstep := mul_le_mul_of_nonneg_left ht (sq_nonneg (m : ℝ))
  unfold cost
  push_cast
  linarith

/-- Every positive trial gives an actual finite dilation. -/
theorem reaches_of_trial {b : ℕ → ℕ} {l : ℕ} {t : ℝ} (h : GrowthTrial b l t) :
    ∃ K : ℕ, Reaches b l K ∧ (K : ℝ) * t ≤ 262144 := by
  obtain ⟨d, hd, r, hr, hu, ht, v, hv, hq⟩ := h
  obtain ⟨A, hA, _, hround⟩ := round_finite (interior_box (Nat.succ_pos l) hv)
  obtain ⟨m, hm, hlo, hhi⟩ := choose_copies hr hu
  obtain ⟨B, hB, hb⟩ := amplify hA m
  refine ⟨cost (2 * m) * d, ⟨Nat.mul_pos (cost_pos (by omega)) (mem_Icc.mp hd).1,
    B, hB, fun i hi => ?_⟩, copies_cost hr hhi ht⟩
  have hmass : r * ((i : ℝ) + 1) ≤ ((trunc A (d * b i)).card : ℝ) :=
    (hq i hi).trans ((hround _ (min_le_right _ _)).trans (Nat.cast_le.mpr
      (card_le_card (trunc_mono A (min_le_left _ _)))))
  have hreal : (i : ℝ) + 1 ≤ (m : ℝ) * (trunc A (d * b i)).card := by
    calc
      _ ≤ (m * r) * ((i : ℝ) + 1) := le_mul_of_one_le_left (by positivity) hlo
      _ = m * (r * ((i : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
  have hnat : i + 1 ≤ m * (trunc A (d * b i)).card := by exact_mod_cast hreal
  rw [mul_assoc]
  exact hnat.trans (hb _)

/-- Two-sided comparison with the actual finite optimum, uniform in all
positive inputs. The constants are explicit and are not optimized. -/
theorem finite_comparison {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) (l : ℕ) :
    1 / (2 : ℝ) ^ 9 ≤ (best b l : ℝ) * growthNumber b l ∧
    (best b l : ℝ) * growthNumber b l ≤ 2 ^ 18 := by
  have h := best_reaches hp l
  have hpos : (0 : ℝ) < best b l := by exact_mod_cast h.1
  constructor
  · have ht := trial_of_reaches hp h
    rwa [← div_div, div_le_iff₀ hpos, mul_comm (growthNumber b l)] at ht
  · rw [mul_comm, ← le_div_iff₀ hpos]
    have hn : {t : ℝ | t = 0 ∨ 0 < t ∧ t ≤ 1 ∧ GrowthTrial b l t}.Nonempty :=
      ⟨0, Or.inl rfl⟩
    apply csSup_le hn
    intro t ht
    rw [le_div_iff₀ hpos]
    rcases ht with rfl | ⟨htp, _, ht'⟩
    · simp
    obtain ⟨K, hK, hc⟩ := reaches_of_trial ht'
    have hle : (best b l : ℝ) ≤ K := by exact_mod_cast best_le hK
    calc
      t * (best b l : ℝ) ≤ t * K := mul_le_mul_of_nonneg_left hle htp.le
      _ = (K : ℝ) * t := mul_comm _ _
      _ ≤ 262144 := hc
      _ = (2 : ℝ) ^ 18 := by norm_num

end PrimitiveGrowth

end
