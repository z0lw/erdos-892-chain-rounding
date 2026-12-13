module

public import Erdos892.SparseKernel
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dyadic prime reserve from Mathlib's Chebyshev estimates

The bounds are only needed at powers of 16. The upper bound at the
lower endpoint and the lower bound at the upper endpoint leave more
than enough primes in between.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

theorem log_sixteen : Real.log 16 = 4 * Real.log 2 := by
  have h := Real.log_pow (2:ℝ) 4
  norm_num at h
  exact h

theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  have h := Real.log_pow (2:ℝ) 2
  norm_num at h
  exact h

theorem count_below (k : ℕ) (hk : 0 < k) :
    ((16^k:ℕ).primeCounting:ℝ) ≤ 2 * 16^k / (k:ℝ) := by
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (1:ℝ) < ↑((16:ℕ)^k) := by exact_mod_cast one_lt_pow₀ (by decide : 1 < 16) hk.ne'
  have h := Chebyshev.pi_le_log4_mul_div hx
  rw [Nat.floor_natCast,Nat.cast_pow,Nat.cast_ofNat,Real.log_sqrt (by positivity),
    Real.log_pow,log_sixteen,log_four] at h
  have he : (16:ℝ)^k = (4^k)^2 := by
    rw [← pow_mul,mul_comm k,pow_mul];norm_num
  have hs : Real.sqrt ((16:ℝ)^k) = 4^k := by rw [he,Real.sqrt_sq (by positivity)]
  rw [hs] at h
  have hb : (k:ℝ) ≤ (4:ℝ)^k := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  refine h.trans ?_
  have hp : (4:ℝ)^k * k ≤ 16^k := by
    rw [he,pow_two]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have eq : 2 * Real.log 2 * 16^k / ((k:ℝ) * (4 * Real.log 2) / 2) = 16^k/(k:ℝ) := by
    field_simp
    ring
  rw [eq]
  field_simp
  linarith

theorem count_above (k : ℕ) (hk : 3 ≤ k) :
    3 * 16^k / (k:ℝ) ≤ ((16^(k+1):ℕ).primeCounting:ℝ) := by
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 4 ≤ (16:ℕ)^(k+1) :=
    (show 4 ≤ 16^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := Chebyshev.pi_ge_of_four_le hx
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,log_sixteen,pow_succ,Nat.cast_add,Nat.cast_one] at h
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  refine le_trans ?_ h
  field_simp
  linarith

theorem count_window (k : ℕ) :
    ((Ioc (16^k) (16^(k+1))).filter Nat.Prime).card + (16^k:ℕ).primeCounting =
      (16^(k+1):ℕ).primeCounting := by
  have he : (Ioc (16^k) (16^(k+1))).filter Nat.Prime =
      (16^(k+1):ℕ).primesLE \ (16^k:ℕ).primesLE := by
    ext p
    simp only [mem_filter,mem_Ioc,mem_sdiff,Nat.mem_primesLE]
    exact ⟨fun ⟨⟨ha,hb⟩,hp⟩ => ⟨⟨hb,hp⟩,fun h => ha.not_ge h.1⟩,
      fun ⟨⟨hb,hp⟩,h⟩ => ⟨⟨lt_of_not_ge (fun ha => h ⟨ha,hp⟩),hb⟩,hp⟩⟩
  rw [he,← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  exact card_sdiff_add_card_eq_card (Nat.primesLE_mono
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem primes_available (k : ℕ) (hk : 32 ≤ k) :
    cap k / 8 ≤ (((Ioc (16^k) (16^(k+1))).filter Nat.Prime).card:ℝ) := by
  have hk0 : 0 < k := by omega
  have he := congrArg (Nat.cast (R := ℝ)) (count_window k)
  rw [Nat.cast_add] at he
  have hu := count_below k hk0
  have hl := count_above k (by omega)
  have hb : cap k / 8 ≤ (16:ℝ)^k/k := by
    unfold cap kernel
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hx : 3 * 16^k / (k:ℝ) = 2 * 16^k/k + 16^k/k := by ring
  linarith

end PrimitiveGrowth.Sparse

end
