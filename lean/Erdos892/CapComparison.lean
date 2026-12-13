module

public import Erdos892.CappedWalk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite product pays for rounding along arbitrarily long chains
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

/-- The same finite number of factors at every starting point. -/
noncomputable def potential (D : ℕ → ℕ) (m a : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 - fee D (2^i*a))^2

variable {D : ℕ → ℕ} {P Q : EdgeMass} {m a b n : ℕ}

theorem potential_pos (h : Schedule D) (hf : Fits D) (m : ℕ) (ha : 0 < a) :
    0 < potential D m a :=
  prod_pos fun i _ => pow_pos (sub_pos.mpr
    (hf.lt_one h (Nat.mul_pos (pow_pos (by decide : 0 < (2:ℕ)) i) ha))) 2

theorem potential_le (h : Schedule D) (hf : Fits D) (m : ℕ) (ha : 0 < a) :
    potential D m a ≤ 1 := by
  refine prod_le_one₀ (fun _ _ => sq_nonneg _) (fun i _ => ?_)
  have hp := hf.lt_one h (show 0 < 2^i*a by positivity)
  simpa using pow_le_pow_left₀ (sub_nonneg.mpr hp.le)
    (sub_le_self 1 (fee_nonneg D (2^i*a))) 2

theorem potential_mono (h : Schedule D) (hf : Fits D) (m : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    potential D m a ≤ potential D m b := by
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => ?_)
  have hp : 0 < 2^i*a := by positivity
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hf.lt_one h hp).le)
    (sub_le_sub_left (hf.anti h hp (Nat.mul_le_mul_left _ hab)) _) _

theorem shift (D : ℕ → ℕ) (m a : ℕ) :
    potential D m a * (1 - fee D (2^m*a))^2 =
      potential D m (2*a) * (1 - fee D a)^2 := by
  unfold potential
  rw [← prod_range_succ,prod_range_succ']
  simp only [pow_succ,mul_assoc,pow_zero,one_mul]

theorem step (h : Schedule D) (hf : Fits D) (ha : Arc a n)
    (hm : 2 * fee D (2^m*a) ≤ fee D a) :
    potential D m a ≤ potential D m n * (1-fee D a) := by
  have hr := sub_pos.mpr (hf.lt_one h ha.1)
  have h2 : 2*a ≤ n := by
    obtain ⟨_,p,hp,rfl⟩ := ha
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hp.two_le
  have hs : 1 - fee D a ≤ (1 - fee D (2^m*a))^2 := by
    nlinarith [sq_nonneg (fee D (2^m*a))]
  calc
    _ ≤ potential D m (2*a) * (1-fee D a) := by
        apply le_of_mul_le_mul_right _ hr
        rw [mul_assoc,← sq,← shift]
        exact mul_le_mul_of_nonneg_left hs (potential_pos h hf m ha.1).le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (potential_mono h hf _ (Nat.mul_pos (by decide) ha.1) h2) hr.le

theorem compare_hits (h : Schedule D) (hf : Fits D)
    (hm : ∀ a, 0 < a → 2 * fee D (2^m*a) ≤ fee D a)
    (hp : Kernel P) (hq : Kernel Q)
    (hle : ∀ a n, Arc a n → (1-fee D a) * P a n ≤ Q a n)
    (n : ℕ) (hn : 0 < n) :
    potential D m 1 * hits P n ≤ potential D m n * hits Q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · simp [he,hits_one]
    have ht : 1 < n := by omega
    rw [hits_gt P ht,hits_gt Q ht,mul_sum,mul_sum]
    refine sum_le_sum (fun a ha => ?_)
    have har := mem_pred.mp ha
    have hx := ih a har.lt har.1
    have hy := step h hf har (hm a har.1)
    calc
      _ = potential D m 1 * hits P a * P a n := by ring
      _ ≤ potential D m a * hits Q a * P a n :=
        mul_le_mul_of_nonneg_right hx (hp.nonneg _ _)
      _ ≤ potential D m n * (1-fee D a) * hits Q a * P a n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hy (hq.hits_nonneg _)) (hp.nonneg _ _)
      _ = potential D m n * (hits Q a * ((1-fee D a) * P a n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hle _ _ har) (hq.hits_nonneg _)) (potential_pos h hf m hn).le

/-- One loss constant, fixed before the real walk and valid at every vertex. -/
theorem dominate (h : Schedule D) (hf : Fits D) :
    ∃ c : ℝ, 0 < c ∧ ∀ P, Kernel P → ∃ Q, Kernel Q ∧ Exact D Q ∧
      ∀ n, 0 < n → c * hits P n ≤ hits Q n := by
  obtain ⟨m,hm⟩ := halves h hf
  refine ⟨potential D m 1,potential_pos h hf m Nat.one_pos,fun P hp => ?_⟩
  obtain ⟨Q,hq,he,hle⟩ := cap_rows h hf hp
  exact ⟨Q,hq,he,fun n hn => (compare_hits h hf hm hp hq hle n hn).trans
    (mul_le_of_le_one_left (hq.hits_nonneg _) (potential_le h hf m hn))⟩

end PrimitiveGrowth.Flow.Caps

end
