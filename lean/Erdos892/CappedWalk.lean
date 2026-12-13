module

public import Erdos892.RowRounding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribing every denominator and all positive prime transitions
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

open scoped Classical

/-- Every prime step receives a positive multiple of the prescribed reciprocal. -/
def Exact (D : ℕ → ℕ) (P : EdgeMass) : Prop :=
  ∀ a n, Arc a n → ∃ u : ℕ, 0 < u ∧ P a n = (u:ℝ)/(D n:ℝ)

/-- The prime ratio p fixes the modulus. Residues are specified independently
at all edges, with no consistency requirement. -/
def Coded (D W : ℕ → ℕ) (z : Table) (P : EdgeMass) : Prop :=
  ∀ a p, 0 < a → Nat.Prime p → ∃ u : ℕ, 0 < u ∧ u % W p = z a p % W p ∧
    P a (a*p) = (u:ℝ)/(D (a*p):ℝ)

theorem Coded.exact {D W : ℕ → ℕ} {z : Table} {P : EdgeMass}
    (h : Coded D W z P) : Exact D P := by
  rintro a n ⟨ha,p,hp,rfl⟩
  obtain ⟨u,hu,_,he⟩ := h a p ha hp
  exact ⟨u,hu,he⟩

/-- Zero numerators are allowed and denominators may be smaller. -/
def Allowed (D : ℕ → ℕ) (P : EdgeMass) : Prop :=
  ∀ a n, Arc a n → ∃ u v : ℕ, 0 < v ∧ v ≤ D n ∧ P a n = (u:ℝ)/(v:ℝ)

/-- Even this weaker restriction suffices for the negative direction. -/
def RootFloor (D : ℕ → ℕ) (P : EdgeMass) : Prop :=
  ∀ p : ℕ, p.Prime → P 1 p = 0 ∨ 1/(D p:ℝ) ≤ P 1 p

variable {D : ℕ → ℕ} {P : EdgeMass} {a n : ℕ}

theorem Exact.allowed (he : Exact D P) (hd : Schedule D) : Allowed D P := by
  intro a n h
  obtain ⟨u,_,hu⟩ := he _ _ h
  exact ⟨u,D n,hd.pos n h.pos,le_rfl,hu⟩

theorem Allowed.floor (h : Allowed D P) : RootFloor D P := by
  intro p hp
  obtain ⟨u,v,hv,hq,hu⟩ := h 1 p ⟨Nat.one_pos,p,hp,one_mul p⟩
  rw [hu]
  by_cases h0 : u = 0
  · exact Or.inl (by simp [h0])
  have hpv : (0:ℝ) < v := by exact_mod_cast hv
  refine Or.inr ((one_div_le_one_div_of_le hpv (Nat.cast_le.mpr hq)).trans ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)) hpv.le

noncomputable def target (a i : ℕ) : ℕ := a * primeAt i

theorem target_inj (ha : 0 < a) : Function.Injective (target a) :=
  fun _ _ h => primeAt_strict.injective (Nat.mul_left_cancel ha h)

theorem target_arc (ha : 0 < a) (i : ℕ) : Arc a (target a i) :=
  ⟨ha,_,primeAt_prime i,rfl⟩

theorem arc_target (h : Arc a n) : ∃ i, target a i = n := by
  obtain ⟨_,p,hp,rfl⟩ := h
  obtain ⟨i,rfl⟩ := primeAt_range hp
  exact ⟨i,rfl⟩

theorem at_primes (hp : Kernel P) (ha : 0 < a) :
    HasSum (fun i => P a (target a i)) 1 :=
  ((target_inj ha).hasSum_iff (f := P a)
    (fun n hn => hp.support a n (fun h => hn (arc_target h)))).mpr (hp.unit _ ha)

noncomputable def assign (D : ℕ → ℕ) (u : Table) : EdgeMass := fun a n =>
  if Arc a n then (u a (Nat.count Nat.Prime (n/a)):ℝ)/(D n:ℝ) else 0

theorem assigned (D : ℕ → ℕ) (u : Table) (ha : 0 < a) (i : ℕ) :
    assign D u a (target a i) = (u a i:ℝ)/(D (target a i):ℝ) := by
  rw [assign,ite_eq_left (target_arc ha i),target,Nat.mul_div_cancel_left _ ha,
    show Nat.count Nat.Prime (primeAt i) = i from Nat.primeCounting'_nth_eq i]

theorem cap_rows {W : ℕ → ℕ} (hd : Schedule D) (hw : Schedule W)
    (hf : Budget D W) (hp : Kernel P) (z : Table) :
    ∃ Q, Kernel Q ∧ Coded D W z Q ∧ ∀ a n, Arc a n → (1-fee D W a) * P a n ≤ Q a n := by
  have aux (a : ℕ) : ∃ u : ℕ → ℕ, 0 < a → (∀ i, 0 < u i ∧ u i % W (primeAt i) = z a (primeAt i) % W (primeAt i)) ∧
      HasSum (fun i => (u i:ℝ)/(D (target a i):ℝ)) 1 ∧
      ∀ i, (1-fee D W a) * P a (target a i) ≤ (u i:ℝ)/(D (target a i):ℝ) := by
    by_cases ha : 0 < a
    · obtain ⟨u,hu⟩ := round_row (q := fun i => D (target a i))
        (w := fun i => W (primeAt i))
        (fun i => hd.pos _ (target_arc ha i).pos) (fun i => hw.pos _ (primeAt_prime i).pos)
        (hf.row hd ha) (hf.lt_one hd ha)
        (fun i => hp.nonneg a (target a i)) (at_primes hp ha) (fun i => z a (primeAt i))
      exact ⟨u,fun _ => hu⟩
    · exact ⟨fun _ => 0,fun h => (ha h).elim⟩
  choose u hu using aux
  have hs : ∀ a n, ¬ Arc a n → assign D u a n = 0 :=
    fun a n h => by simp [assign,h]
  refine ⟨assign D u,⟨fun a n => ?_,hs,fun a ha => ?_⟩,?_,?_⟩
  · unfold assign
    split <;> positivity
  · refine ((target_inj ha).hasSum_iff (f := assign D u a)
      (fun n hn => hs a n (fun h => hn (arc_target h)))).mp ?_
    exact (hu a ha).2.1.congr_fun fun i => assigned D u ha i
  · intro a p ha hpr
    obtain ⟨i,rfl⟩ := primeAt_range hpr
    exact ⟨u a i,((hu a ha).1 i).1,((hu a ha).1 i).2,assigned D u ha i⟩
  · intro a n hn
    obtain ⟨i,rfl⟩ := arc_target hn
    rw [assigned D u hn.1]
    exact (hu a hn.1).2.2 i

end PrimitiveGrowth.Flow.Caps

end
