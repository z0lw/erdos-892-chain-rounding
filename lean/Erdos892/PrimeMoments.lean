module

public import Erdos892.PeakCriterion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting small prime factors over one or more complete periods
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Windows

noncomputable def flag (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
noncomputable def tally (S : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ S, flag p n
noncomputable def mean (S : Finset ℕ) : ℝ := ∑ p ∈ S, 1/(p:ℝ)
def period (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

variable {S : Finset ℕ} {p q N : ℕ}

theorem multiple_sum (hp : 0 < p) (N : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, flag p n * g n = ∑ k ∈ Icc 1 (N/p), g (k*p) := by
  simp only [flag,ite_mul,one_mul,zero_mul,← sum_filter]
  symm
  refine sum_bij (fun k _ => k*p) ?_ (fun _ _ _ _ h => Nat.mul_right_cancel hp h) ?_
    (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hp,(Nat.le_div_iff_mul_le hp).mp hu⟩,
      dvd_mul_left _ _⟩
  · intro n hn
    obtain ⟨ht,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    exact ⟨n/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hp,
      Nat.div_le_div_right hu⟩,Nat.div_mul_cancel hd⟩

theorem flag_sum (hp : 0 < p) (N : ℕ) :
    ∑ n ∈ Icc 1 N, flag p n = ((N/p:ℕ):ℝ) := by
  simpa [Nat.card_Icc] using multiple_sum hp N (fun _ => 1)

theorem period_pos (hs : ∀ p ∈ S, Nat.Prime p) : 0 < period S :=
  prod_pos fun p h => (hs p h).pos

theorem period_dvd (hp : p ∈ S) : p ∣ period S :=
  dvd_prod_of_mem (fun p => p) hp

theorem first_moment (hs : ∀ p ∈ S, Nat.Prime p) (hn : period S ∣ N) :
    ∑ n ∈ Icc 1 N, tally S n = ↑N * mean S := by
  unfold tally mean
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [flag_sum (hs p hp).pos,Nat.cast_div_charZero ((period_dvd hp).trans hn)]
  ring

theorem pair_upper (hp : p.Prime) (hq : q.Prime) (N : ℕ) :
    ∑ n ∈ Icc 1 N, flag p n * flag q n ≤
    (N:ℝ) * (1/p) * (1/q) + if p = q then (N:ℝ) * (1/p) else 0 := by
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl]
    have h (n : ℕ) : flag p n * flag p n = flag p n := by unfold flag; split <;> simp
    simp only [h,flag_sum hp.pos,mul_one_div]
    exact (Nat.cast_div_le (m := N) (n := p)).trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right he,add_zero]
    have hc := (Nat.coprime_primes hp hq).mpr he
    calc
      _ ≤ ∑ n ∈ Icc 1 N, flag (p*q) n := by
        refine sum_le_sum (fun n _ => ?_)
        by_cases h : p ∣ n ∧ q ∣ n
        · simp [flag,h.1,h.2,hc.mul_dvd_of_dvd_of_dvd h.1 h.2]
        · rcases not_and_or.mp h with h|h <;> simp [flag,h] <;> split <;> norm_num
      _ = ((N/(p*q):ℕ):ℝ) := flag_sum (Nat.mul_pos hp.pos hq.pos) _
      _ ≤ (N:ℝ) / ↑(p*q) := Nat.cast_div_le
      _ = _ := by rw [Nat.cast_mul]; ring

theorem second_moment (hs : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (tally S n)^2 ≤ (N:ℝ)*mean S*mean S + (N:ℝ)*mean S := by
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ Icc 1 N, flag p n * flag q n := by
      simp only [tally,sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun n _ => mul_comm _ _
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((N:ℝ) * (1/p) * (1/q) + if p = q then (N:ℝ) * (1/p) else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => pair_upper (hs p hp) (hs q hq) N
    _ = _ := by
      have he (p : ℕ) (hp : p ∈ S) :
          (∑ q ∈ S, ((N:ℝ) * (1/p) * (1/q) + if p = q then (N:ℝ) * (1/p) else 0)) =
            (N:ℝ) * (1/p) * mean S + (N:ℝ) * (1/p) := by
        rw [sum_add_distrib,sum_ite_eq,ite_eq_left hp,← mul_sum]
        rfl
      rw [sum_congr rfl he,sum_add_distrib,← sum_mul,← mul_sum]
      rfl

theorem variance (hs : ∀ p ∈ S, Nat.Prime p) (hn : period S ∣ N) :
    ∑ n ∈ Icc 1 N, (tally S n - mean S)^2 ≤ (N:ℝ) * mean S := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    first_moment hs hn,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  nlinarith [second_moment hs N]

end PrimitiveGrowth.Windows

end
