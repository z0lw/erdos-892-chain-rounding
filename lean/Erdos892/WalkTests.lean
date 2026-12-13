module

public import Erdos892.PrimeWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalent convergence tests using integer tables and fully supported prime walks
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

variable {X : ℕ → ℕ} {w : ℕ → ℝ} {P : EdgeMass} {g : Table} {n : ℕ}

theorem of_factor {p n : ℕ} (hp : p ∈ n.primeFactors) :
    Arc (n/p) n ∧ n/(n/p) = p := by
  obtain ⟨hq,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have ha := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hq.pos
  have he := Nat.div_mul_cancel hd
  exact ⟨⟨ha,p,hq,he⟩,(Nat.eq_div_of_mul_eq_right ha.ne' he).symm⟩

theorem Arc.factor {a n : ℕ} (h : Arc a n) :
    n/a ∈ n.primeFactors ∧ n/(n/a) = a := by
  obtain ⟨ha,p,hp,rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ ha,Nat.mul_div_cancel _ hp.pos]
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,(Nat.mul_pos ha hp.pos).ne'⟩,rfl⟩

/-- Target-indexed notation for the usual recursion over distinct prime divisors. -/
theorem hits_primes (P : EdgeMass) (hn : 1 < n) :
    hits P n = ∑ p ∈ n.primeFactors, hits P (n/p) * P (n/p) n := by
  rw [hits_gt P hn]
  symm
  exact sum_bij' (fun p _ => n/p) (fun a _ => n/a)
    (fun _ hp => mem_pred.mpr (of_factor hp).1) (fun _ ha => (mem_pred.mp ha).factor.1)
    (fun _ hp => (of_factor hp).2) (fun _ ha => (mem_pred.mp ha).factor.2)
    (fun _ _ => rfl)

def EveryGrid (X : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ g : Table, Grid g → Converges X w (visit g)

def EveryFullGrid (X : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ g : Table, Saturated g → Converges X w (visit g)

def EveryWalk (X : ℕ → ℕ) (w : ℕ → ℝ) (B : EdgeMass → Prop) : Prop :=
  ∀ P, Kernel P → B P → Converges X w (hits P)

theorem EveryFlow.grids (h : EveryFlow X w) : EveryGrid X w := by
  intro g hg
  rw [show visit g = income 1 (value g) from funext (visit_eq g)]
  exact h _ hg.law

theorem EveryGrid.full (h : EveryGrid X w) : EveryFullGrid X w :=
  fun g hg => h g hg.grid

theorem EveryFullGrid.flows (h : EveryFullGrid X w) (hp : ∀ i, 0 < X i)
    (hw : ∀ i, 0 ≤ w i) : EveryFlow X w := by
  intro e he
  obtain ⟨g,hg,hd⟩ := saturate_dom he
  exact (h _ hg).dom hp hw he.nonneg (by norm_num : (0:ℝ) < 1/32) hd

theorem EveryFlow.walks (h : EveryFlow X w) (B : EdgeMass → Prop) : EveryWalk X w B := by
  intro P hp _
  rw [show hits P = income 1 (traffic P) from funext (hits_eq P)]
  exact h _ hp.law

theorem EveryWalk.full {B : EdgeMass → Prop} (h : EveryWalk X w B)
    (hb : ∀ P, Kernel P → Small P → B P) : EveryFullGrid X w := by
  intro g hg
  rw [show visit g = hits (transition g) from (funext hg.grid.hits).symm]
  exact h _ hg.kernel (hb _ hg.kernel hg.grid.small)

theorem grid_iff (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    EveryFlow X w ↔ EveryGrid X w :=
  ⟨EveryFlow.grids,fun h => h.full.flows hp hw⟩

theorem full_iff (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) :
    EveryFlow X w ↔ EveryFullGrid X w :=
  ⟨fun h => h.grids.full,fun h => h.flows hp hw⟩

theorem walk_iff (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i)
    {B : EdgeMass → Prop} (hb : ∀ P, Kernel P → Small P → B P) :
    EveryFlow X w ↔ EveryWalk X w B :=
  ⟨fun h => h.walks B,fun h => (h.full hb).flows hp hw⟩

/-- The main grid criterion with arbitrary increments. -/
theorem quota_grid (hm : Monotone X) (hp : ∀ i, 2 ≤ X i) (hw : ∀ i, 0 ≤ w i) :
    (∃ c : ℝ, 0 < c ∧ Meets X (fun i => c * quota w i)) ↔ EveryGrid X w :=
  (quota_flows hm hp hw).trans
    (grid_iff (fun i => lt_of_lt_of_le (by decide : 0 < 2) (hp i)) hw)

theorem growth_grid (b : ℕ → ℕ) (hm : Monotone b) (hp : ∀ i, 0 < b i) :
    HasMajorant b ↔ ∀ g : Table, Grid g → Summable (fun i => low (visit g) (b i)) := by
  simpa only [EveryGrid,Converges,one_mul] using
    (growth_flows hm hp).trans (grid_iff hp (fun _ => zero_le_one))

theorem density_grid (n : ℕ → ℕ) (hn : StrictMono n) (hp : ∀ i, 0 < n i) :
    DenseAt (dyadic n) ↔ ∀ g : Table, Grid g →
      Summable (fun i => (dyadic n i:ℝ) * low (visit g) (dyadic n i)) :=
  (density_flows n hn hp).trans (grid_iff (dyadic_pos n) (fun _ => Nat.cast_nonneg _))

theorem growth_walks (b : ℕ → ℕ) (hm : Monotone b) (hp : ∀ i, 0 < b i)
    {B : EdgeMass → Prop} (hb : ∀ P, Kernel P → Small P → B P) :
    HasMajorant b ↔ ∀ P, Kernel P → B P → Summable (fun i => low (hits P) (b i)) := by
  simpa only [EveryWalk,Converges,one_mul] using
    (growth_flows hm hp).trans (walk_iff hp (fun _ => zero_le_one) hb)

theorem density_walks (n : ℕ → ℕ) (hn : StrictMono n) (hp : ∀ i, 0 < n i)
    {B : EdgeMass → Prop} (hb : ∀ P, Kernel P → Small P → B P) :
    DenseAt (dyadic n) ↔ ∀ P, Kernel P → B P →
      Summable (fun i => (dyadic n i:ℝ) * low (hits P) (dyadic n i)) :=
  (density_flows n hn hp).trans
    (walk_iff (dyadic_pos n) (fun _ => Nat.cast_nonneg _) hb)

end PrimitiveGrowth.Flow

end
