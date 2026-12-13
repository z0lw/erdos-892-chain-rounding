module

public import Erdos892.CapCosts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact rational rows on an arbitrary prescribed grid
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

open Filter

noncomputable def rem (q : ℕ → ℕ) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | i+1 => rem q y i - (⌊(q i:ℝ) * rem q y i⌋₊ : ℝ)/(q i:ℝ)

noncomputable def spend (q : ℕ → ℕ) (y : ℝ) (i : ℕ) : ℕ :=
  ⌊(q i:ℝ) * rem q y i⌋₊

variable {q : ℕ → ℕ} {y r : ℝ} {f : ℕ → ℝ}

theorem rem_ge (hq : ∀ i, 0 < q i) (hy : 0 ≤ y) (i : ℕ) : 0 ≤ rem q y i := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    have hp : (0:ℝ) < q i := by exact_mod_cast hq i
    rw [rem,sub_nonneg,div_le_iff₀' hp]
    exact Nat.floor_le (by positivity)

theorem rem_lt (hq : ∀ i, 0 < q i) (y : ℝ) (i : ℕ) :
    rem q y (i+1) < 1/(q i:ℝ) := by
  have hp : (0:ℝ) < q i := by exact_mod_cast hq i
  rw [rem,sub_lt_iff_lt_add,← add_div,lt_div_iff₀' hp,add_comm]
  exact Nat.lt_floor_add_one _

theorem rem_eq (q : ℕ → ℕ) (y : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (spend q y i:ℝ)/(q i:ℝ) = y - rem q y n := by
  induction n with
  | zero => simp [rem]
  | succ i ih =>
    rw [sum_range_succ,ih,rem,spend]
    ring

/-- A row has infinitely many arbitrarily fine positions. -/
theorem exact_change (hq : ∀ i, 0 < q i) (hc : Summable (fun i => 1/(q i:ℝ))) (hy : 0 ≤ y) :
    HasSum (fun i => (spend q y i:ℝ)/(q i:ℝ)) y := by
  have hp : ∀ i, 0 ≤ (spend q y i:ℝ)/(q i:ℝ) := by intros; positivity
  have hb : ∀ n, ∑ i ∈ range n, (spend q y i:ℝ)/(q i:ℝ) ≤ y := by
    intro n
    rw [rem_eq]
    exact sub_le_self _ (rem_ge hq hy _)
  have hs := summable_of_sum_range_le hp hb
  suffices he : ∑' i, (spend q y i:ℝ)/(q i:ℝ) = y by
    have h := hs.hasSum
    rw [he] at h
    exact h
  refine le_antisymm (Real.tsum_le_of_sum_range_le hp hb) (le_of_forall_pos_le_add ?_)
  intro ε he
  obtain ⟨i,hi⟩ := (hc.tendsto_atTop_zero.eventually (gt_mem_nhds he)).exists
  change 1/(q i:ℝ) < ε at hi
  have hh := hs.sum_le_tsum (range (i+1)) (fun i _ => hp i)
  rw [rem_eq] at hh
  linarith [(rem_lt hq y i).trans hi]

/-- Positive numerators, exact normalization and pointwise lower bounds on a row. -/
theorem round_row (hq : ∀ i, 0 < q i) (hc : HasSum (fun i => 1/(q i:ℝ)) r)
    (hr : r < 1) (hp : ∀ i, 0 ≤ f i) (hs : HasSum f 1) :
    ∃ g : ℕ → ℕ, (∀ i, 0 < g i) ∧ HasSum (fun i => (g i:ℝ)/(q i:ℝ)) 1 ∧
      ∀ i, (1-r) * f i ≤ (g i:ℝ)/(q i:ℝ) := by
  let u : ℕ → ℕ := fun i => ⌊(q i:ℝ) * ((1-r) * f i)⌋₊ + 1
  let v : ℕ → ℝ := fun i => (u i:ℝ)/(q i:ℝ)
  have hv : ∀ i, 0 ≤ v i := fun i => by unfold v; positivity
  have hu (i : ℕ) : v i ≤ (1-r) * f i + 1/(q i:ℝ) := by
    have hqi : (0:ℝ) < q i := by exact_mod_cast hq i
    have hai := mul_nonneg (sub_nonneg.mpr hr.le) (hp i)
    simp only [v,u,Nat.cast_add,Nat.cast_one,add_div]
    exact add_le_add_left ((div_le_iff₀' hqi).mpr (Nat.floor_le (by positivity))) _
  have ht := (hs.mul_left (1-r)).add hc
  have hb := ht.summable.of_nonneg_of_le hv hu
  have hl : (∑' i, v i) ≤ 1 :=
    (hb.tsum_le_tsum hu ht.summable).trans_eq (ht.tsum_eq.trans (by ring))
  let y := 1 - ∑' i, v i
  refine ⟨fun i => u i + spend q y i,fun i => Nat.add_pos_left (Nat.succ_pos _) _,?_,?_⟩
  · have he := hb.hasSum.add (exact_change hq hc.summable (sub_nonneg.mpr hl))
    rw [add_sub_cancel] at he
    exact he.congr_fun fun i => by simp only [v,y,Nat.cast_add,add_div]
  · intro i
    have hi : (0:ℝ) < q i := by exact_mod_cast hq i
    have hk : (1-r) * f i < v i := by
      simp only [v,u,Nat.cast_add,Nat.cast_one,lt_div_iff₀' hi]
      exact Nat.lt_floor_add_one _
    rw [Nat.cast_add,add_div]
    exact hk.le.trans (le_add_of_nonneg_right (by positivity))

end PrimitiveGrowth.Flow.Caps

end
