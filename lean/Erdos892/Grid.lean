module

public import Erdos892.PrimeSquares
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive integer allocations with one unit of source mass
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

abbrev Table := ℕ → ℕ → ℕ

noncomputable def value (g : Table) : EdgeMass :=
  fun a n => (g a n : ℝ) / (n:ℝ)^2

/-- The integer numerator at a vertex. A single chip starts at 1. -/
noncomputable def chips (g : Table) (n : ℕ) : ℕ :=
  if n = 1 then 1 else ∑ a ∈ pred n, g a n

noncomputable def visit (g : Table) (n : ℕ) : ℝ := (chips g n : ℝ) / (n:ℝ)^2

theorem visit_eq (g : Table) (n : ℕ) : visit g n = income 1 (value g) n := by
  by_cases he : n = 1
  · subst n
    simp [visit,chips,income_one]
  · simp [visit,chips,he,income,value,Nat.cast_sum,sum_div]

theorem visit_one (g : Table) : visit g 1 = 1 := by rw [visit_eq,income_one]

theorem visit_pos (g : Table) (n : ℕ) : 0 ≤ visit g n := by
  unfold visit
  positivity

/-- The tests are local and rational, with a strictly positive integer on every prime step. -/
structure Grid (g : Table) : Prop where
  positive : ∀ a n, Arc a n → 1 ≤ g a n
  row : ∀ a, 0 < a → ∀ N, out (value g) a N ≤ visit g a

variable {g h : Table} {a n N : ℕ} {e d : EdgeMass}

theorem Grid.law (hg : Grid g) : Law 1 (value g) := by
  refine ⟨zero_le_one,fun a n _ => ?_,fun a ha N => ?_⟩
  · unfold value; positivity
  · rw [← visit_eq]
    exact hg.row _ ha _

theorem Grid.visit_le (hg : Grid g) (hn : 0 < n) : visit g n ≤ 1 := by
  rw [visit_eq]
  exact hg.law.le_root hn

theorem Grid.chips_pos (hg : Grid g) (hn : 0 < n) : 0 < chips g n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|he
  · subst n; simp [chips]
  obtain ⟨a,ha⟩ := pred_exists he
  rw [chips,ite_eq_right he.ne']
  exact (hg.positive a n (mem_pred.mp ha)).trans
    (single_le_sum (f := fun u => g u n) (fun _ _ => Nat.zero_le _) ha)

theorem Grid.chips_le (hg : Grid g) (hn : 0 < n) : chips g n ≤ n^2 := by
  have hs : 0 < (n:ℝ)^2 := by positivity
  have hh := (div_le_one hs).mp (hg.visit_le hn)
  exact_mod_cast hh

theorem Grid.entry_le (hg : Grid g) (ha : Arc a n) : g a n ≤ n^2 := by
  have hs : 0 < (n:ℝ)^2 := by have := ha.pos; positivity
  have hh := (div_le_one hs).mp (hg.law.edge_le ha)
  exact_mod_cast hh

/-- Approximation from below with an explicit allowance for the error. -/
structure Close (e d : EdgeMass) : Prop where
  pos : ∀ a n, Arc a n → 0 ≤ d a n
  le : ∀ a n, Arc a n → d a n ≤ e a n
  error : ∀ a n, Arc a n → (n:ℝ)^2 * (e a n - d a n) ≤ 1/4

theorem Law.close (he : Law 1 e) : Close e e :=
  ⟨he.pos,fun _ _ _ => le_rfl,fun _ _ _ => by norm_num⟩

noncomputable def digitize (d : EdgeMass) : Table :=
  fun a n => 1 + ⌊((n:ℝ)^2 * d a n + 31) / 32⌋₊

theorem digitize_pos (d : EdgeMass) (a n : ℕ) : 1 ≤ digitize d a n :=
  Nat.le_add_right _ _

theorem digitize_lower (hd : Close e d) (ha : Arc a n) :
    (1/32) * e a n + (123/128)/(n:ℝ)^2 ≤ value (digitize d) a n := by
  have hh := Nat.lt_floor_add_one (((n:ℝ)^2 * d a n + 31) / 32)
  have hh' := hd.error _ _ ha
  have hn : 0 < (n:ℝ) := by exact_mod_cast ha.pos
  unfold value digitize
  rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem digitize_upper (hd : Close e d) (ha : Arc a n) :
    value (digitize d) a n ≤ (1/32) * e a n + (63/32)/(n:ℝ)^2 := by
  have hh := Nat.floor_le (show 0 ≤ ((n:ℝ)^2 * d a n + 31) / 32 by
    have := hd.pos _ _ ha
    positivity)
  have hh' := mul_le_mul_of_nonneg_left (hd.le _ _ ha) (sq_nonneg (n:ℝ))
  have hn : 0 < (n:ℝ) := by exact_mod_cast ha.pos
  unfold value digitize
  rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem digitize_visit (hd : Close e d) (hn : 0 < n) :
    (1/32) * income 1 e n + (123/128)/(n:ℝ)^2 ≤ visit (digitize d) n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|he
  · subst n
    rw [visit_one,income_one]
    norm_num
  rw [visit_eq,income_gt _ _ he,income_gt _ _ he,mul_sum]
  let c := (123/128)/(n:ℝ)^2
  obtain ⟨a,ha⟩ := pred_exists he
  have hh : c ≤ ∑ _u ∈ pred n, c :=
    single_le_sum (f := fun _ => c) (fun _ _ => by unfold c; positivity) ha
  refine (add_le_add le_rfl hh).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hu => digitize_lower hd (mem_pred.mp hu)

theorem digitize_spend (he : Law 1 e) (hd : Close e d) (ha : 0 < a) (N : ℕ) :
    out (value (digitize d)) a N ≤
      (1/32)*income 1 e a + (245/256)/(a:ℝ)^2 := by
  have h := sum_le_sum (s := succ a N)
    (fun _ hn => digitize_upper hd (mem_succ.mp hn).1)
  rw [sum_add_distrib,← mul_sum] at h
  refine h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (he.spend a ha N) (by norm_num)) ?_)
  have hb := mul_le_mul_of_nonneg_left (successor_bound ha N) (show (0:ℝ) ≤ 63/32 by norm_num)
  rw [mul_sum] at hb
  simp_rw [← mul_div_assoc,mul_one] at hb
  convert hb using 1
  ring

theorem digitize_grid (he : Law 1 e) (hd : Close e d) : Grid (digitize d) := by
  refine ⟨fun a n _ => digitize_pos d a n,fun a ha N => ?_⟩
  exact (digitize_spend he hd ha N).trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_right (by norm_num : (245:ℝ)/256 ≤ 123/128)
      (sq_nonneg (a:ℝ)))).trans (digitize_visit hd ha))

theorem digitize_dom (hd : Close e d) (n : ℕ) (hn : 0 < n) :
    (1/32) * income 1 e n ≤ visit (digitize d) n :=
  (le_add_of_nonneg_right (by positivity)).trans (digitize_visit hd hn)

end PrimitiveGrowth.Flow

end
