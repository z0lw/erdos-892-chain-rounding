module

public import Erdos892.WindowStep
public import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform gaps in the scales of positive density for every fractional plan
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Windows

open PeakLP

variable {S : Finset ℕ} {M N : ℕ} {δ : ℝ} {f z : ℕ → ℝ}

/-- Exact complete-period tests avoid endpoint losses at all the smaller cutoffs. -/
theorem iterate_step (hf : Plan f z) (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : 0 < δ) (hm : 1 ≤ δ^2 * mean S)
    (k : ℕ) (hdv : period S ^ k ∣ N) (hl : M * period S ^ k ≤ N)
    (hx : ∀ X ∈ Icc M N, 2*δ*X ≤ ∑ n ∈ Icc 1 X, f n) :
    (k:ℝ)*δ*N ≤ ∑ n ∈ Icc 1 N, z n := by
  induction k generalizing N with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact sum_nonneg fun n hn => (hf.nonneg (mem_Icc.mp hn).1).trans
      (hf.box n (mem_Icc.mp hn).1).2.1
  | succ k ih =>
    have hpos := period_pos hs
    have hlo : M ≤ N :=
      (Nat.le_mul_of_pos_right _ (pow_pos hpos (k+1))).trans hl
    rw [pow_succ] at hdv hl
    have he : period S ∣ N := (dvd_mul_left _ _).trans hdv
    rw [Nat.cast_succ,add_mul,one_mul]
    refine increment hf hs he hd hm (hx _ (mem_Icc.mpr ⟨hlo,le_rfl⟩)) (fun p hp => ?_)
    have hh := period_dvd hp
    have hx' : M * period S ^ k ≤ N/p := by
      rw [Nat.le_div_iff_mul_le (hs p hp).pos,mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hh))).trans hl
    refine ih (Nat.dvd_div_of_mul_dvd ?_) hx' (fun X hX => hx _
      (mem_Icc.mpr ⟨(mem_Icc.mp hX).1,(mem_Icc.mp hX).2.trans (Nat.div_le_self _ _)⟩))
    rw [mul_comm]
    exact (Nat.mul_dvd_mul_left _ hh).trans hdv

theorem large_prime_sum (T : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ T < mean S := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (c := T) (fun p => by dsimp; positivity) (fun s => ?_)
  have hu := h (s.image (fun p : Nat.Primes => (p:ℕ))) (by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact a.property)
  have hi : Function.Injective (fun p : Nat.Primes => (p:ℕ)) := fun _ _ h => Subtype.ext h
  rw [mean,sum_image (s := s) hi.injOn] at hu
  exact hu

/-- No positive density floor can persist through a sufficiently long multiplicative
interval. The interval ratio depends only on the floor, even for fractional weights. -/
theorem thin (c : ℝ) (hc : 0 < c) :
    ∃ R : ℕ, 0 < R ∧ ∀ f z : ℕ → ℝ, Plan f z → ∀ M : ℕ, 0 < M →
      ∃ X ∈ Icc M (M*R), (∑ n ∈ Icc 1 X, f n) < c * X := by
  let δ := c / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨S,hs,hu⟩ := large_prime_sum (1 / δ^2)
  have hm : 1 ≤ δ^2 * mean S := ((div_lt_iff₀' (by positivity)).mp hu).le
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have hi : 1 < (k:ℝ)*δ := (div_lt_iff₀ hd).mp hk
  let R := period S ^ k
  have hR : 0 < R := pow_pos (period_pos hs) _
  refine ⟨R,hR,fun f z hf M hM => ?_⟩
  by_contra! hx
  have he := iterate_step (M := M) hf hs hd hm k (dvd_mul_left R M) le_rfl
    (fun X hX => by rw [show 2*δ=c by unfold δ; ring]; exact hx _ hX)
  have hl : ∑ n ∈ Icc 1 (M*R), z n ≤ ((M*R:ℕ):ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Icc 1 (M*R), (1:ℝ) :=
        sum_le_sum fun n hn => (hf.box n (mem_Icc.mp hn).1).2.2
      _ = _ := by simp [Nat.card_Icc]
  exact (not_le_of_gt (lt_mul_of_one_lt_left (by positivity : (0:ℝ) < ↑(M*R)) hi)) (he.trans hl)

theorem primitive_thin (c : ℝ) (hc : 0 < c) :
    ∃ R : ℕ, 0 < R ∧ ∀ A : Set ℕ, Primitive A → ∀ M : ℕ, 0 < M →
      ∃ X ∈ Icc M (M*R), ((trunc A X).card:ℝ) < c * X := by
  obtain ⟨R,hR,h⟩ := thin c hc
  refine ⟨R,hR,fun A ha M hM => ?_⟩
  obtain ⟨f,z,hf,he⟩ := from_set ha
  obtain ⟨X,hX,hx⟩ := h f z hf M hM
  exact ⟨X,hX,(he X).symm.trans_lt hx⟩

end PrimitiveGrowth.Windows

end
