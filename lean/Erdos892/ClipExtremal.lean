module

public import Erdos892.SharpClip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The overlap cost at 1 and the extremal first deadline

Pair n with 2n and charge the remaining odd integers to the vertex 1.
The same bound is attained via the singleton and the upper half.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.GrowthLP

open PeakLP

def doubled (N : ℕ) := (Icc 1 (N/2)).image (2 * ·)

theorem doubled_sum (N : ℕ) (y : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, (if n ∈ doubled N then y (n/2) else 0) =
      ∑ d ∈ Icc 1 (N/2), y d := by
  have h : doubled N ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
    rw [mem_Icc] at hd ⊢
    omega
  rw [sum_ite_mem,inter_eq_right.mpr h,doubled,sum_image]
  · exact sum_congr rfl fun d _ => congrArg y (Nat.mul_div_cancel_left d (by decide))
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he

theorem first_cost {N : ℕ} (hN : 0 < N) {f z : ℕ → ℝ} (hf : Plan f z) :
    (∑ n ∈ Icc 1 N, f n) ≤ (capacity N:ℝ) * (1-f 1) + f 1 := by
  let y (n : ℕ) := z n - f 1
  have h1 := (hf.box 1 Nat.one_pos).2.1
  have hb (n : ℕ) (hn : n ∈ Icc 1 N) :
      f n + (if n ∈ doubled N then y (n/2) else 0) ≤
        y n + (if n = 1 then f 1 else 0) := by
    by_cases h : n ∈ doubled N
    · rw [ite_eq_left h]
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      have hp : 0 < d := (mem_Icc.mp hd).1
      rw [Nat.mul_div_cancel_left _ (by decide),ite_eq_right (by omega)]
      unfold y
      linarith [hf.step d (2*d) hp (by omega) (dvd_mul_left d 2)]
    · rw [ite_eq_right h]
      by_cases hn1 : n = 1
      · subst n
        rw [ite_eq_left rfl]
        unfold y
        linarith
      · rw [ite_eq_right hn1]
        have hp : 1 < n := lt_of_le_of_ne (mem_Icc.mp hn).1 (Ne.symm hn1)
        unfold y
        linarith [hf.step 1 n Nat.one_pos hp (one_dvd n)]
  have hh := sum_le_sum hb
  rw [sum_add_distrib,sum_add_distrib,doubled_sum,
    sum_ite_eq_of_mem' _ 1 (fun _ => f 1) (mem_Icc.mpr ⟨le_rfl,hN⟩)] at hh
  have he : ∑ d ∈ Icc 1 (N/2), y d + ∑ n ∈ Ioc (N/2) N, y n = ∑ n ∈ Icc 1 N, y n := by
    have eq (t : ℕ) : Icc 1 t = Ioc 0 t := by ext; simp; omega
    rw [eq,eq]
    exact sum_Ioc_consecutive y (Nat.zero_le _) (Nat.div_le_self _ _)
  have hle : ∑ n ∈ Ioc (N/2) N, y n ≤ (capacity N:ℝ)*(1-f 1) := by
    refine (sum_le_card_nsmul _ _ (1-f 1) ?_).trans ?_
    · intro n hn
      unfold y
      linarith [(hf.box n ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)).2.2]
    · rw [nsmul_eq_mul,Nat.card_Ioc];exact le_rfl
  linarith

variable {b : ℕ → ℕ} {l N : ℕ}

theorem first_upper (hN : 0 < N) (hb : b 0 = 1) (l : ℕ) :
    optimum b l N ≤ retention l N := by
  have hw : 1 ≤ (capacity N:ℝ) := by exact_mod_cast capacity_pos hN
  apply optimum_le (retention_pos _ hN).le
  intro t _ _ h
  obtain ⟨f,z,hf,hq⟩ := trial_iff.mp h
  have h1 := hq 0 (Nat.zero_le _)
  rw [hb,min_eq_left hN,Icc_self,sum_singleton,Nat.cast_zero,zero_add,mul_one] at h1
  have ht := (hq l le_rfl).trans (mono_sum hf (min_le_right _ _))
  rw [retention,le_div_iff₀ (by have := capacity_pos hN;positivity)]
  linarith [first_cost hN hf,mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr h1)]

theorem delayed_lower (hN : 0 < N) (hp : 0 < b 0)
    (hb : ∀ i ≤ l, 0 < i → N ≤ b i) :
    retention l N ≤ optimum b l N := by
  have hw : 0 < (capacity N:ℝ) := by exact_mod_cast capacity_pos hN
  have hw' : 0 < (capacity N:ℝ) + l := by positivity
  have hA : Primitive {1} := by simp [Primitive]
  obtain ⟨f,z,hf,he⟩ := from_set hA
  obtain ⟨g,v,hg,hgN⟩ := top_plan N
  have h1 (m : ℕ) (hm : 0 < m) : ∑ n ∈ Icc 1 m, f n = 1 := by
    have ht : trunc {1} m = {1} := by
      ext n;rw [mem_trunc,Set.mem_singleton_iff,mem_singleton]
      exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ (show 1 ≤ 1 ∧ 1 ≤ m from ⟨le_rfl,hm⟩),h⟩⟩
    rw [he,ht,card_singleton,Nat.cast_one]
  have hr : retention l N ≤ 1 :=
    (div_le_one hw').mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine le_level (retention_pos _ hN) hr (trial_iff.mpr
    ⟨_,_,plan_blend hf hg hw (Nat.cast_nonneg l),fun i hi => ?_⟩)
  rw [blend_sum,retention,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hw'.le
  by_cases h : i = 0
  · subst i
    rw [Nat.cast_zero,h1 _ (lt_min hp hN)]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (nonneg_sum hg (min (b 0) N))]
  · rw [min_eq_right (hb i hi (Nat.pos_of_ne_zero h)),hgN,h1 _ hN]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hw.le]

theorem delayed_exact (hN : 0 < N) (hb : b 0 = 1)
    (h : ∀ i ≤ l, 0 < i → N ≤ b i) :
    optimum b l N = retention l N :=
  le_antisymm (first_upper hN hb l) (delayed_lower hN (by omega) h)

end PrimitiveGrowth.GrowthLP

end
