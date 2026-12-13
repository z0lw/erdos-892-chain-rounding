module

public import Erdos892.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact spending of an arbitrary nonnegative slack using integer steps
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

open scoped Classical

noncomputable def line (a : ℕ) (r : ℕ → ℕ) (n : ℕ) : ℝ :=
  if Arc a n then (r n : ℝ) / (n:ℝ)^2 else 0

theorem line_nonneg (a : ℕ) (r : ℕ → ℕ) (n : ℕ) : 0 ≤ line a r n := by
  unfold line
  split <;> positivity

theorem line_add (a : ℕ) (r s : ℕ → ℕ) :
    line a (fun n => r n + s n) = fun n => line a r n + line a s n := by
  funext n
  simp only [line,Nat.cast_add,add_div]
  split <;> simp

theorem Law.partial_row {g : Table} {R : ℝ} (hg : Law R (value g)) {a : ℕ} (ha : 0 < a) (u : Finset ℕ) :
    ∑ n ∈ u, line a (g a) n ≤ income R (value g) a := by
  rw [show ∑ n ∈ u, line a (g a) n =
      ∑ n ∈ u.filter (Arc a), value g a n by rw [sum_filter]; rfl]
  refine le_trans ?_ (hg.spend a ha (u.sup id))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by unfold value; positivity)
  intro n hn
  obtain ⟨h,h'⟩ := mem_filter.mp hn
  exact mem_succ.mpr ⟨h',le_sup (f := id) h⟩

noncomputable def total (g : Table) (a : ℕ) : ℝ := ∑' n, line a (g a) n

theorem Law.total_le {g : Table} {R : ℝ} (hg : Law R (value g)) {a : ℕ} (ha : 0 < a) :
    total g a ≤ income R (value g) a :=
  Real.tsum_le_of_sum_le (line_nonneg _ _) (hg.partial_row ha)

theorem Law.has_total {g : Table} {R : ℝ} (hg : Law R (value g)) {a : ℕ} (ha : 0 < a) :
    HasSum (line a (g a)) (total g a) :=
  (summable_of_sum_range_le (c := income R (value g) a) (line_nonneg _ _)
    (fun n => hg.partial_row ha (range n))).hasSum

/-- Leave targets through L unchanged. Then spend the largest multiple of 1/n² that fits. -/
noncomputable def rest (L a : ℕ) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n+1 => rest L a y n -
      if Arc a n ∧ L < n then (⌊(n:ℝ)^2 * rest L a y n⌋₊ : ℝ)/(n:ℝ)^2 else 0

noncomputable def extra (L a : ℕ) (y : ℝ) (n : ℕ) : ℕ :=
  if L < n then ⌊(n:ℝ)^2 * rest L a y n⌋₊ else 0

theorem rest_succ (L a : ℕ) (y : ℝ) (n : ℕ) :
    rest L a y (n+1) = rest L a y n - line a (extra L a y) n := by
  rw [rest]
  by_cases h : L < n <;> simp [line,extra,h]

variable {L a n : ℕ} {y : ℝ}

theorem rest_nonneg (a : ℕ) (hy : 0 ≤ y) (n : ℕ) : 0 ≤ rest L a y n := by
  induction n with
  | zero => simpa only [rest] using hy
  | succ n ih =>
    rw [rest,sub_nonneg]
    split
    · next h =>
      have hn : (0:ℝ) < n := by exact_mod_cast h.1.pos
      rw [div_le_iff₀' (by positivity)]
      exact Nat.floor_le (by positivity)
    · exact ih

theorem rest_lt (h : Arc a n ∧ L < n) (y : ℝ) : rest L a y (n+1) < 1/(n:ℝ)^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.1.pos
  rw [rest,ite_eq_left h,sub_lt_iff_lt_add,← add_div,lt_div_iff₀' (by positivity),add_comm]
  exact Nat.lt_floor_add_one _

theorem used (L a : ℕ) (y : ℝ) (N : ℕ) :
    ∑ n ∈ range N, line a (extra L a y) n = y - rest L a y N := by
  induction N with
  | zero => simp [rest]
  | succ N ih =>
    rw [sum_range_succ,ih,rest_succ]
    ring

theorem tiny_step (L : ℕ) (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ n, (Arc a n ∧ L < n) ∧ 1/(n:ℝ)^2 < ε := by
  obtain ⟨x,hx⟩ := exists_nat_gt (1/ε)
  obtain ⟨p,hp',hq⟩ := Nat.exists_infinite_primes (max x (L+1))
  obtain ⟨hp,hl⟩ := max_le_iff.mp hp'
  have har : Arc a (a*p) := ⟨ha,p,hq,rfl⟩
  have hn : (0:ℝ) < ↑(a*p) := by exact_mod_cast har.pos
  refine ⟨a*p,⟨har,hl.trans (Nat.le_mul_of_pos_left p ha)⟩,(one_div_lt (by positivity) he).mpr (hx.trans_le ?_)⟩
  have hle : x ≤ (a*p)^2 :=
    (hp.trans (Nat.le_mul_of_pos_left p ha)).trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ har.pos)
  exact_mod_cast hle

theorem spend_extra (L : ℕ) (ha : 0 < a) (hy : 0 ≤ y) : HasSum (line a (extra L a y)) y := by
  have hp := line_nonneg a (extra L a y)
  have hb (N : ℕ) : ∑ n ∈ range N, line a (extra L a y) n ≤ y := by
    rw [used]
    exact sub_le_self _ (rest_nonneg _ hy _)
  have hs := summable_of_sum_range_le hp hb
  suffices he : ∑' n, line a (extra L a y) n = y by
    have h := hs.hasSum
    rw [he] at h
    exact h
  refine le_antisymm (Real.tsum_le_of_sum_range_le hp hb) (le_of_forall_pos_le_add ?_)
  intro ε he
  obtain ⟨n,hn,hε⟩ := tiny_step L ha he
  have hh := hs.sum_le_tsum (range (n+1)) (fun i _ => hp i)
  rw [used] at hh
  linarith [(rest_lt hn y).trans hε]

end PrimitiveGrowth.Flow

end
