module

public import Erdos892.GridPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-open intervals, including degenerate intervals and lattice endpoints
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

open scoped BigOperators

noncomputable def hit (x y t : ℝ) : ℝ := if x ≤ t ∧ t < y then 1 else 0

theorem hit_nonneg (x y t : ℝ) : 0 ≤ hit x y t := by unfold hit;split <;> norm_num

theorem surface_count {Q : ℕ} (hQ : 0 < Q)
    {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) :
    y - x ≤ 2 * grid Q (hit x y) + 1 / (Q:ℝ) := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  let A := ⌈x*(Q:ℝ)⌉₊
  let C := ⌈y*(Q:ℝ)⌉₊
  have hC : C ≤ Q := Nat.ceil_le.mpr (by nlinarith)
  let s := (range (2*Q)).filter fun j : ℕ => x ≤ (j:ℝ)/Q ∧ (j:ℝ)/Q < y
  have hc : Ico A C ⊆ s := by
    intro j hj
    obtain ⟨hj',hj''⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (le_div_iff₀ hp).mpr (Nat.ceil_le.mp hj'),
      (div_lt_iff₀ hp).mpr (Nat.lt_ceil.mp hj'')⟩
  have hle : (C:ℝ) ≤ s.card + (A:ℝ) := by
    have hc' := card_le_card hc
    rw [Nat.card_Ico] at hc'
    exact_mod_cast (show C ≤ s.card + A by omega)
  have ha : (A:ℝ) < x*Q+1 := Nat.ceil_lt_add_one (mul_nonneg hx hp.le)
  have hb : y*Q ≤ (C:ℝ) := Nat.le_ceil _
  rw [grid,expect_eq_sum_div_card,card_range,Nat.cast_mul,Nat.cast_ofNat]
  unfold hit
  rw [sum_boole]
  change y - x ≤ 2 * ((s.card:ℝ) / (2*Q)) + 1 / Q
  field_simp
  linarith

noncomputable def mesh (B : ℕ) (s : Profile) : ℝ := 1 / (2:ℝ)^precision B s

theorem mesh_pos (B : ℕ) (s : Profile) : 0 < mesh B s := by unfold mesh;positivity

theorem hit_bound {B : ℕ} {s : Profile} (hr : Readable B s)
    (hb : ∀ a ∈ s, B ≤ a.h) (hs : Thin s Cell.h)
    {f z : ℝ} (hf : f ≤ z) (hz : z ≤ 1) :
    f ≤ 2 * (𝔼 u ∈ words s, 𝔼 j ∈ rows B, hit (z-f) z (phase B j u)) + mesh B s := by
  have h0 : ∀ x, 2 - cost s ≤ x → hit (z-f) z x = 0 := by
    intro x hx
    unfold hit
    exact ite_eq_right fun h => by linarith [h.2,cost_le hs]
  have h1 := phase_grid hr hb _ (hit_nonneg _ _) h0
  have h2 := surface_count (show (0:ℕ) < 2^precision B s by positivity) (sub_nonneg.mpr hf) hz
  rw [Nat.cast_pow,Nat.cast_ofNat] at h2
  unfold mesh
  linarith

end PrimitiveGrowth.Blocks

end
