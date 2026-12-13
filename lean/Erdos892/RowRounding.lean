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

noncomputable def rem (v : ℕ → ℝ) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | i+1 => rem v y i - (⌊rem v y i / v i⌋₊ : ℝ) * v i

noncomputable def spend (v : ℕ → ℝ) (y : ℝ) (i : ℕ) : ℕ :=
  ⌊rem v y i / v i⌋₊

variable {q w : ℕ → ℕ} {y r : ℝ} {v f : ℕ → ℝ}

theorem rem_ge (hv : ∀ i, 0 < v i) (hy : 0 ≤ y) (i : ℕ) : 0 ≤ rem v y i := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [rem,sub_nonneg,← le_div_iff₀ (hv i)]
    exact Nat.floor_le (div_nonneg ih (hv i).le)

theorem rem_lt (hv : ∀ i, 0 < v i) (y : ℝ) (i : ℕ) :
    rem v y (i+1) < v i := by
  have hh := (div_lt_iff₀ (hv i)).mp (Nat.lt_floor_add_one (rem v y i / v i))
  rw [rem]
  linarith

theorem rem_eq (v : ℕ → ℝ) (y : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (spend v y i:ℝ)*v i = y - rem v y n := by
  induction n with
  | zero => simp [rem]
  | succ i ih =>
    rw [sum_range_succ,ih,rem,spend]
    ring

/-- A row has infinitely many arbitrarily fine positions. -/
theorem exact_change (hv : ∀ i, 0 < v i) (hc : Summable v) (hy : 0 ≤ y) :
    HasSum (fun i => (spend v y i:ℝ)*v i) y := by
  have hp : ∀ i, 0 ≤ (spend v y i:ℝ)*v i :=
    fun i => mul_nonneg (Nat.cast_nonneg _) (hv i).le
  have hb : ∀ n, ∑ i ∈ range n, (spend v y i:ℝ)*v i ≤ y := by
    intro n
    rw [rem_eq]
    exact sub_le_self _ (rem_ge hv hy _)
  have hs := summable_of_sum_range_le hp hb
  suffices he : ∑' i, (spend v y i:ℝ)*v i = y by
    have h := hs.hasSum
    rw [he] at h
    exact h
  refine le_antisymm (Real.tsum_le_of_sum_range_le hp hb) (le_of_forall_pos_le_add ?_)
  intro ε he
  obtain ⟨i,hi⟩ := (hc.tendsto_atTop_zero.eventually (gt_mem_nhds he)).exists
  change v i < ε at hi
  have hh := hs.sum_le_tsum (range (i+1)) (fun i _ => hp i)
  rw [rem_eq] at hh
  linarith [(rem_lt hv y i).trans hi]

/-- First integer at least k with the prescribed residue. -/
def align (k m z : ℕ) : ℕ := k + (m - k%m + z)%m

theorem align_ge (k m z : ℕ) : k ≤ align k m z := Nat.le_add_right _ _

theorem align_le (k m z : ℕ) (hm : 0 < m) :
    align (k+1) m z ≤ k + m := by
  unfold align
  have h := Nat.mod_lt (m - (k+1)%m + z) hm
  omega

theorem align_mod (k m z : ℕ) (hm : 0 < m) : align k m z % m = z % m := by
  rw [align,Nat.add_mod_mod,← Nat.mod_add_mod k m,← add_assoc,
    Nat.add_sub_of_le (Nat.mod_lt k hm).le,Nat.add_mod_left]

/-- Positive numerators of arbitrarily prescribed residues, exact normalization
and pointwise lower bounds on a row. -/
theorem round_row (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hc : HasSum (fun i => (w i:ℝ)/(q i:ℝ)) r)
    (hr : r < 1) (hp : ∀ i, 0 ≤ f i) (hs : HasSum f 1) (z : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, (∀ i, 0 < g i ∧ g i % w i = z i % w i) ∧
      HasSum (fun i => (g i:ℝ)/(q i:ℝ)) 1 ∧
      ∀ i, (1-r) * f i ≤ (g i:ℝ)/(q i:ℝ) := by
  let k := fun i => ⌊(q i:ℝ) * ((1-r) * f i)⌋₊
  let u : ℕ → ℕ := fun i => align (k i+1) (w i) (z i)
  let a : ℕ → ℝ := fun i => (u i:ℝ)/(q i:ℝ)
  let v : ℕ → ℝ := fun i => (w i:ℝ)/(q i:ℝ)
  have hv : ∀ i, 0 < v i := fun i => div_pos (by exact_mod_cast hw i) (by exact_mod_cast hq i)
  have ha : ∀ i, 0 ≤ a i := fun i => by unfold a; positivity
  have hu (i : ℕ) : a i ≤ (1-r) * f i + (w i:ℝ)/(q i:ℝ) := by
    have hqi : (0:ℝ) < q i := by exact_mod_cast hq i
    have hai := mul_nonneg (sub_nonneg.mpr hr.le) (hp i)
    have hk : (u i:ℝ) ≤ (k i:ℝ) + (w i:ℝ) := by exact_mod_cast align_le (k i) _ (z i) (hw i)
    refine (div_le_div_of_nonneg_right hk hqi.le).trans ?_
    rw [add_div]
    exact add_le_add_left ((div_le_iff₀' hqi).mpr (Nat.floor_le (by positivity))) _
  have ht := (hs.mul_left (1-r)).add hc
  have hb := ht.summable.of_nonneg_of_le ha hu
  have hl : (∑' i, a i) ≤ 1 :=
    (hb.tsum_le_tsum hu ht.summable).trans_eq (ht.tsum_eq.trans (by ring))
  let y := 1 - ∑' i, a i
  refine ⟨fun i => u i + w i * spend v y i,fun i => ⟨?_,?_⟩,?_,?_⟩
  · exact Nat.add_pos_left ((Nat.succ_pos _).trans_le (align_ge _ _ _)) _
  · rw [Nat.add_mul_mod_self_left]
    exact align_mod _ _ _ (hw i)
  · have he := hb.hasSum.add (exact_change hv hc.summable (sub_nonneg.mpr hl))
    rw [add_sub_cancel] at he
    exact he.congr_fun fun i => by
      simp only [a,y,v,Nat.cast_add,Nat.cast_mul,add_div]
      ring
  · intro i
    have hi : (0:ℝ) < q i := by exact_mod_cast hq i
    have hk : (1-r) * f i < (↑(k i+1):ℝ)/(q i:ℝ) := by
      rw [Nat.cast_add,Nat.cast_one,lt_div_iff₀' hi]
      exact Nat.lt_floor_add_one _
    exact hk.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((align_ge _ _ _).trans (Nat.le_add_right (u i) _))) hi.le)

end PrimitiveGrowth.Flow.Caps

end
