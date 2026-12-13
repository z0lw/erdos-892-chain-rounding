module

public import Erdos892.CappedWalk
public import Erdos892.WalkTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturation at the first row and an obstruction to detecting divergence
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

/-- The walk takes every possible first step. -/
def Starts (P : EdgeMass) : Prop := ∀ p : ℕ, p.Prime → P 1 p ≠ 0

/-- The class has arbitrarily cheap common cutoffs after removing walks that
miss a prime altogether. The cutoff can depend on the requested accuracy. -/
def Cheap (B : EdgeMass → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 2 ≤ M ∧
    ∀ P, Kernel P → B P → Starts P → (M:ℝ) * hits P M ≤ ε

def Minimum (D W : ℕ → ℕ) (P : EdgeMass) : Prop :=
  ∀ p : ℕ, p.Prime → P 1 p = 0 ∨ (W p:ℝ)/(D p:ℝ) ≤ P 1 p

variable {p : ℕ} {P : EdgeMass} {D W : ℕ → ℕ}

theorem prime_visit (P : EdgeMass) (hp : p.Prime) : hits P p = P 1 p := by
  rw [hits_primes P hp.one_lt,hp.primeFactors,sum_singleton,Nat.div_self hp.pos,hits_one,one_mul]

theorem root_distribution (h : Kernel P) :
    HasSum (fun p : Nat.Primes => P 1 p) 1 := by
  rw [← primes_reindex (f := P 1)]
  simpa only [target,one_mul] using at_primes h Nat.one_pos

/-- The proof covers a divergent reciprocal sum as well as a sum exactly one. -/
theorem forced (hf : ¬ Budget D W) (hp : Kernel P) (hr : Minimum D W P) (hs : Starts P)
    (p : ℕ) (hpr : p.Prime) : P 1 p = (W p:ℝ)/(D p:ℝ) := by
  have hl (q : Nat.Primes) : (W q:ℝ)/(D q:ℝ) ≤ P 1 q := (hr q q.2).resolve_left (hs q q.2)
  have hh := (primes_reindex (P 1)).mpr (root_distribution hp)
  have hb (i : ℕ) : cost D W 1 i ≤ P 1 (primeAt i) := by
    simpa [cost] using hl ⟨primeAt i,primeAt_prime i⟩
  have hu := hh.summable.of_nonneg_of_le (cost_nonneg _ _ _) hb
  refine le_antisymm ?_ (hl ⟨p,hpr⟩)
  by_contra! hk
  obtain ⟨i,hi⟩ := primeAt_range hpr
  have hlt : cost D W 1 i < P 1 (primeAt i) := by simpa [cost,hi] using hk
  have ht := Summable.tsum_lt_tsum_of_nonneg (cost_nonneg _ _ _) hb hlt hh.summable
  exact hf ⟨_,ht.trans_eq hh.tsum_eq,root_sum_iff.mp hu.hasSum⟩

theorem small_prime (hp : Kernel P) (ε : ℝ) (he : 0 < ε) :
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) * P 1 p ≤ ε := by
  by_contra! hn
  apply Nat.Primes.not_summable_one_div
  refine ((root_distribution hp).summable.mul_left ε⁻¹).of_nonneg_of_le
    (fun p => by positivity) (fun p => ?_)
  have hpr : (0:ℝ) < p := by exact_mod_cast p.2.pos
  rw [le_inv_mul_iff₀ he,mul_one_div,div_le_iff₀' hpr]
  exact (hn p p.2).le

theorem minimum_cheap (hf : ¬ Budget D W) : Cheap (Minimum D W) := by
  intro ε he
  by_cases hex : ∃ P, Kernel P ∧ Minimum D W P ∧ Starts P
  · obtain ⟨P,hp,hr,hs⟩ := hex
    obtain ⟨p,hpr,hc⟩ := small_prime hp ε he
    refine ⟨p,hpr.two_le,fun Q hq hq' hqs => ?_⟩
    rw [prime_visit Q hpr,forced hf hq hq' hqs p hpr,← forced hf hp hr hs p hpr]
    exact hc
  · exact ⟨2,le_rfl,fun P hp hr hs => (hex ⟨P,hp,hr,hs⟩).elim⟩

theorem root_cheap (hf : ¬ Fits D) : Cheap (RootFloor D) := by
  have hh := minimum_cheap (D := D) (W := unitWidth) (fun he => hf (unit_budget.mp he))
  have he : Minimum D unitWidth = RootFloor D := by
    funext P
    simp only [Minimum,unitWidth,Nat.cast_one,RootFloor]
  exact he ▸ hh

theorem zero_minimum (h : Coded D W (fun _ _ => 0) P) : Minimum D W P := by
  intro p hp
  obtain ⟨u,hu,he,hr⟩ := h 1 p Nat.one_pos hp
  rw [one_mul] at hr
  have hv : W p ∣ u := Nat.dvd_of_mod_eq_zero (by simpa using he)
  exact Or.inr (hr ▸ (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_dvd hu hv)) (Nat.cast_nonneg (D p))))

end PrimitiveGrowth.Flow.Caps

end
