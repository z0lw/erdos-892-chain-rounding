module

public import Erdos892.ClipExtremal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Best possible retention for every horizon and for clipping at the prefix length

The counterexamples are strictly increasing. Even the special case
N equal to the prefix length requires a loss arbitrarily close to three.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.GrowthLP

def delayed (M i : ℕ) := if i = 0 then 1 else M+i

theorem delayed_strict {M : ℕ} (hM : 0 < M) : StrictMono (delayed M) := by
  intro i j h
  unfold delayed
  split <;> split <;> omega

theorem delayed_pos (M i : ℕ) : 0 < delayed M i := by unfold delayed; split <;> omega

theorem delayed_value {N M : ℕ} (hN : 0 < N) (h : N ≤ M) (l : ℕ) :
    optimum (delayed M) l N = retention l N := by
  refine delayed_exact hN (by simp [delayed]) ?_
  intro i _ hi
  rw [delayed,ite_eq_right hi.ne']
  omega

theorem sharp_horizon {l N : ℕ} (hl : 0 < l) (hN : 0 < N)
    {c : ℝ} (hc : retention l N < c) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∀ i, 0 < b i) ∧
      optimum b l N < c * raw b l := by
  let r := retention l N
  have hr : 0 < r := retention_pos _ hN
  have hpos : 0 < c-r := sub_pos.mpr hc
  obtain ⟨m,hm⟩ := exists_nat_gt (r*l/(c-r))
  let M := 2*(m+N)
  have hMN : N ≤ M := by unfold M;omega
  have hM := hN.trans_le hMN
  have hW : m ≤ capacity M := by unfold capacity M;omega
  have hw' : (m:ℝ) ≤ capacity M := by exact_mod_cast hW
  have hlt := (div_lt_iff₀ hpos).mp (hm.trans_le hw')
  have hh : r < c * retention l M := by
    have hp := capacity_pos hM
    rw [retention,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith
  have hb : M ≤ delayed M l := by rw [delayed,ite_eq_right hl.ne'];omega
  refine ⟨delayed M,delayed_strict hM,delayed_pos M,?_⟩
  rw [delayed_value hN hMN,raw]
  refine hh.trans_le (mul_le_mul_of_nonneg_left ?_ (hr.trans hc).le)
  rw [← delayed_value hM le_rfl]
  exact monotone hb

theorem sharp_third {c : ℝ} (hc : 1/3 < c) :
    ∃ (b : ℕ → ℕ) (l : ℕ), StrictMono b ∧ (∀ i, 0 < b i) ∧ score b l < c * raw b l := by
  have hpos : 0 < 3*c-1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (c/(3*c-1))
  have hx : 0 < (k:ℝ) := lt_trans (div_pos (by linarith) hpos) hk
  have hp : 0 < k := by exact_mod_cast hx
  let l := 2*k-1
  have hl : 0 < l := by unfold l;omega
  have hW : capacity (l+1) = k := by unfold capacity l;omega
  have he : (l:ℝ)+1 = 2*k := by exact_mod_cast (show l+1=2*k by unfold l;omega)
  have hb : retention l (l+1) < c := by
    rw [retention,hW,div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hpos).mp hk,congrArg (fun t : ℝ => c*t) he]
  obtain ⟨b,hb',hb'',hs⟩ := sharp_horizon hl (Nat.succ_pos _) hb
  exact ⟨b,l,hb',hb'',hs⟩

theorem sharp_universal (c : ℝ) :
    (∀ b : ℕ → ℕ, StrictMono b → (∀ i, 0 < b i) → ∀ l,
      c * raw b l ≤ score b l) ↔ c ≤ 1/3 := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨b,l,hb,hp,hs⟩ := sharp_third he
    exact hs.not_ge (h b hb hp l)
  · intro h b _ _ l
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ raw b l from (level_bounded _).1)
    exact hm.trans (by rw [one_div,← div_eq_inv_mul];exact clip_third _ _ _)

end PrimitiveGrowth.GrowthLP

end
