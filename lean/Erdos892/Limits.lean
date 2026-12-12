module

public import Erdos892.Asymptotic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Placement expressed with real limits

These conversions verify the integer limit conditions in Asymptotic.
There is one approximating sequence for the entire limit.
-/

@[expose] public section

open Filter Topology

namespace PrimitiveGrowth

theorem outgrows_iff {x b : ℕ → ℕ} (hb : ∀ i, 0 < b i) :
    Outgrows x b ↔ Tendsto (fun i => (x i : ℝ) / b i) atTop atTop := by
  have hbr (i : ℕ) : 0 < (b i : ℝ) := by exact_mod_cast hb i
  rw [tendsto_atTop]
  constructor
  · intro h v
    obtain ⟨M, hM⟩ := exists_nat_gt v
    obtain ⟨N, hN⟩ := h M
    refine eventually_atTop.mpr ⟨N, fun i hi => hM.le.trans ?_⟩
    rw [le_div_iff₀ (hbr i)]
    exact_mod_cast hN i hi
  · intro h M
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h M)
    refine ⟨N, fun i hi => ?_⟩
    exact_mod_cast (le_div_iff₀ (hbr i)).mp (hN i hi)

private theorem ratio_le {m z x : ℕ} (hm : 0 < m) (hx : 0 < x) :
    m*z ≤ (m+1)*x ↔ (z : ℝ) / x ≤ 1 + 1 / (m : ℝ) := by
  have hr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < (x : ℝ) := by exact_mod_cast hx
  have he : (1 : ℝ) + 1 / m = ((m : ℝ)+1)/m := by
    rw [add_div, div_self hr.ne']
  rw [he, div_le_div_iff₀ hs hr, mul_comm (z : ℝ)]
  exact_mod_cast Iff.rfl

theorem fits_iff {c x : ℕ → ℕ} (hx : ∀ i, 0 < x i) :
    Fits c x ↔ (∀ i, x i ≤ c i) ∧ Tendsto (fun i => (c i : ℝ) / x i) atTop (𝓝 1) := by
  unfold Fits
  refine and_congr_right fun hxc => ⟨fun h => tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    refine Eventually.of_forall fun i => ha.trans_le ?_
    have hp : 0 < (x i : ℝ) := by exact_mod_cast hx i
    rw [le_div_iff₀ hp, one_mul]
    exact_mod_cast hxc i
  · intro a ha
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    obtain ⟨N, hN⟩ := h (m+1)
    refine eventually_atTop.mpr ⟨N, fun i hi =>
      ((ratio_le (Nat.succ_pos m) (hx i)).mp (hN i hi)).trans_lt ?_⟩
    rw [Nat.cast_succ, add_comm, ← lt_sub_iff_add_lt]
    exact hm
  · intro h m
    rcases m.eq_zero_or_pos with he|hp
    · subst m
      exact ⟨0, fun i _ => by simp⟩
    have hm : 0 < (m : ℝ) := by exact_mod_cast hp
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_lt_const
      (lt_add_of_pos_right 1 (one_div_pos.mpr hm)))
    exact ⟨N, fun i hi => (ratio_le hp (hx i)).mpr (hN i hi).le⟩

/-- A limit-theoretic version of Theorem 1.1 (i) iff (iii). -/
theorem limit_placement (b : ℕ → ℕ) (hm : StrictMono b) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔
      ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
        Tendsto (fun i => (x i : ℝ) / b i) atTop atTop →
        ∃ c : ℕ → ℕ, IsPrimitiveSeq c ∧ (∀ i, x i ≤ c i) ∧
          Tendsto (fun i => (c i : ℝ) / x i) atTop (𝓝 1) := by
  rw [growth_numbers_iff hp, asymptotic_placement b hm hp]
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun hx => ?_
  simp only [outgrows_iff hp, fits_iff hx]

end PrimitiveGrowth
