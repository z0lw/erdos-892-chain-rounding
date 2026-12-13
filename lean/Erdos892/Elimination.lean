module

public import Erdos892.Quadratic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite theorem of alternatives by elimination
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

variable {Y V : Type*}

/-- Finite one-dimensional systems, allowing empty sets and equality. -/
theorem one_coordinate (S : Finset Y) (a b : Y → ℝ)
    (zero : ∀ y ∈ S, a y = 0 → 0 ≤ b y)
    (cross : ∀ y ∈ S, ∀ z ∈ S, a y < 0 → 0 < a z → a y * b z ≤ a z * b y) :
    ∃ t : ℝ, ∀ y ∈ S, a y * t ≤ b y := by
  classical
  let L := S.filter (fun y => a y < 0)
  let R := S.filter (fun y => 0 < a y)
  let r (y : Y) := b y / a y
  have sep : ∃ t, (∀ y ∈ L, r y ≤ t) ∧ (∀ y ∈ R, t ≤ r y) := by
    by_cases hl : L.Nonempty
    · obtain ⟨u,hu,hm⟩ := L.exists_max_image r hl
      refine ⟨r u,hm,?_⟩
      intro v hv
      obtain ⟨hs,ha⟩ := mem_filter.mp hu
      obtain ⟨ht,hb⟩ := mem_filter.mp hv
      unfold r
      rw [div_le_iff_of_neg ha, ← mul_div_right_comm, div_le_iff₀ hb]
      nlinarith [cross u hs v ht ha hb]
    · by_cases hr : R.Nonempty
      · obtain ⟨v,_,h⟩ := R.exists_min_image r hr
        exact ⟨r v,fun y hy => (hl ⟨y,hy⟩).elim,h⟩
      · exact ⟨0,fun y hy => (hl ⟨y,hy⟩).elim,fun y hy => (hr ⟨y,hy⟩).elim⟩
  obtain ⟨t,hl,hr⟩ := sep
  refine ⟨t,fun y hy => ?_⟩
  rw [mul_comm]
  rcases lt_trichotomy (a y) 0 with h|h|h
  · exact (div_le_iff_of_neg h).mp (hl _ (mem_filter.mpr ⟨hy,h⟩))
  · rw [h,mul_zero]
    exact zero _ hy h
  · exact (le_div_iff₀ h).mp (hr _ (mem_filter.mpr ⟨hy,h⟩))

/-- Each price y specifies the inequality sum A(y,v) x(v) ≤ D(y).
Only closure under nonnegative linear combinations is needed. -/
structure Prices (Y V : Type*) where
  mix : ℝ → Y → ℝ → Y → Y
  A : Y → V → ℝ
  D : Y → ℝ
  amix : ∀ r y s z v, A (mix r y s z) v = r * A y v + s * A z v
  dmix : ∀ r y s z, D (mix r y s z) = r * D y + s * D z

namespace Prices

variable (p : Prices Y V)

def Cone (G : Y → Prop) : Prop :=
  ∀ r y s z, 0 ≤ r → G y → 0 ≤ s → G z → G (p.mix r y s z)

noncomputable def residual (F : Finset V) (x : V → ℝ) (y : Y) :=
  p.D y - ∑ v ∈ F, p.A y v * x v

theorem residual_mix (F : Finset V) (x : V → ℝ) (r : ℝ) (y : Y) (s : ℝ) (z : Y) :
    p.residual F x (p.mix r y s z) =
      r * p.residual F x y + s * p.residual F x z := by
  unfold residual
  simp only [p.dmix,p.amix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

/-- A nonnegative price for every balanced combination gives a solution
to any finite set of the inequalities. No implicit compactness assumption
about the family of all inequalities occurs here. -/
theorem feasible (F : Finset V) (G : Y → Prop) (S : Finset Y)
    (hcone : p.Cone G) (hs : ∀ y ∈ S, G y)
    (hpos : ∀ y, G y → (∀ v ∈ F, p.A y v = 0) → 0 ≤ p.D y) :
    ∃ x : V → ℝ, ∀ y ∈ S, ∑ v ∈ F, p.A y v * x v ≤ p.D y := by
  classical
  induction F using Finset.induction_on generalizing G S with
  | empty =>
    refine ⟨fun _ => 0,fun y hy => ?_⟩
    simpa using hpos y (hs y hy) (by simp)
  | @insert v F hv ih =>
    let a (y : Y) := p.A y v
    let G' (y : Y) := G y ∧ a y = 0
    let L := S.filter (fun y => a y < 0)
    let R := S.filter (fun y => 0 < a y)
    let pair (u : Y × Y) := p.mix (a u.2) u.1 (-a u.1) u.2
    let S' := S.filter (fun y => a y = 0) ∪ (L ×ˢ R).image pair
    have hc' : p.Cone G' := by
      intro r y s z hr hy ht hz
      refine ⟨hcone r y s z hr hy.1 ht hz.1,?_⟩
      change p.A _ v = 0
      rw [p.amix, show p.A y v = 0 from hy.2,show p.A z v = 0 from hz.2]
      ring
    have hs' : ∀ y ∈ S', G' y := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · exact ⟨hs _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      obtain ⟨⟨u,w⟩,hw,rfl⟩ := mem_image.mp h
      obtain ⟨hu,hd⟩ := mem_product.mp hw
      obtain ⟨hu,h1⟩ := mem_filter.mp hu
      obtain ⟨hd,h2⟩ := mem_filter.mp hd
      refine ⟨hcone _ _ _ _ h2.le (hs u hu) (neg_nonneg.mpr h1.le) (hs w hd),?_⟩
      simp only [pair,a,p.amix]
      ring
    have hpos' : ∀ y, G' y → (∀ i ∈ F, p.A y i = 0) → 0 ≤ p.D y := by
      intro y hy h
      refine hpos y hy.1 (fun i hi => ?_)
      rcases mem_insert.mp hi with rfl|hi
      · exact hy.2
      · exact h i hi
    obtain ⟨x,hx⟩ := ih G' S' hc' hs' hpos'
    have zero : ∀ y ∈ S, a y = 0 → 0 ≤ p.residual F x y := by
      intro y hy h
      exact sub_nonneg.mpr (hx y (mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)))
    have cross : ∀ y ∈ S, ∀ z ∈ S, a y < 0 → 0 < a z →
        a y * p.residual F x z ≤ a z * p.residual F x y := by
      intro y hy z hz h1 h2
      have h : pair (y,z) ∈ S' :=
        mem_union_right _ (mem_image.mpr ⟨(y,z),
          mem_product.mpr ⟨mem_filter.mpr ⟨hy,h1⟩,mem_filter.mpr ⟨hz,h2⟩⟩,rfl⟩)
      have hr : 0 ≤ p.residual F x (pair (y,z)) := sub_nonneg.mpr (hx _ h)
      change 0 ≤ p.residual F x (p.mix (a z) y (-a y) z) at hr
      rw [p.residual_mix,neg_mul,← sub_eq_add_neg] at hr
      exact sub_nonneg.mp hr
    obtain ⟨t,ht⟩ := one_coordinate S a (p.residual F x) zero cross
    refine ⟨Function.update x v t,fun y hy => ?_⟩
    rw [sum_insert hv,Function.update_self]
    have E : ∑ i ∈ F, p.A y i * Function.update x v t i =
        ∑ i ∈ F, p.A y i * x i := by
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ v from fun he => hv (he ▸ hi))]
    rw [E]
    exact le_sub_iff_add_le.mp (ht y hy)

end Prices

end PrimitiveGrowth.Flow

end
