module

public import Erdos892.LinearSlack
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full unused fraction cannot always be guaranteed
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

/-- Flat through 6 and exponential thereafter. -/
def flatSix (n : ℕ) : ℕ := if n ≤ 6 then 8 else 2^n

theorem flat_low (n : ℕ) : 8 ≤ flatSix n := by
  unfold flatSix
  split
  · exact le_rfl
  · exact (show 8 ≤ 2^3 by decide).trans (pow_right_mono₀ (by decide : 1 ≤ (2:ℕ)) (by omega))

theorem flat_schedule : Schedule flatSix := by
  refine ⟨fun n _ => lt_of_lt_of_le (by decide : 0 < 8) (flat_low n),fun n m h => ?_⟩
  by_cases he : n ≤ 6
  · rw [flatSix,ite_eq_left he]
    exact flat_low _
  simp only [flatSix,ite_eq_right he,ite_eq_right (show ¬m ≤ 6 by omega)]
  exact pow_right_mono₀ (by decide : 1 ≤ (2:ℕ)) h

theorem flat_budget : Budget flatSix unitWidth ∧ fee flatSix unitWidth 1 ≤ 25/64 := by
  let f := cost flatSix unitWidth 1
  have h3 : 7 ≤ primeAt 3 := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    (by decide : Nat.count Nat.Prime 7 ≤ 3)
  have he : HasSum (fun i : ℕ => (1/128:ℝ)*(1/2)^i) (1/64) := by
    convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
      (1/128) using 1
    norm_num
  have hu (i : ℕ) : f (i+3) ≤ (1/128:ℝ)*(1/2)^i := by
    have hi : i+7 ≤ primeAt (i+3) :=
      (Nat.add_le_add_left h3 i).trans (primeAt_strict.add_le_nat i 3)
    have hn : ¬primeAt (i+3) ≤ 6 := by omega
    have hp : (2:ℝ)^(i+7) ≤ 2^primeAt (i+3) := pow_right_mono₀ (by norm_num) hi
    simp only [f,cost,unitWidth,Nat.cast_one,one_mul,flatSix,ite_eq_right hn,
      Nat.cast_pow,Nat.cast_ofNat]
    refine (one_div_le_one_div_of_le (by positivity) hp).trans_eq ?_
    rw [pow_add,div_pow]
    norm_num
  have hs : Summable (fun i => f (i+3)) :=
    he.summable.of_nonneg_of_le (fun i => cost_nonneg _ _ _ _) hu
  have ht := (summable_nat_add_iff 3).mp hs
  have hs3 : ∑ i ∈ range 3, f i ≤ 3/8 := by
    refine (sum_le_sum (g := fun _ => (1/8:ℝ)) (fun i _ => ?_)).trans_eq (by norm_num)
    simpa only [f,cost,unitWidth,Nat.cast_one,one_mul,Nat.cast_ofNat] using
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
        (show (8:ℝ) ≤ flatSix (primeAt i) by exact_mod_cast flat_low _))
  have hl : (∑' i, f i) ≤ 25/64 := by
    rw [← ht.sum_add_tsum_nat_add 3]
    linarith [(hs.tsum_le_tsum hu he.summable).trans_eq he.tsum_eq]
  exact ⟨⟨_,hl.trans_lt (by norm_num),root_sum_iff.mp ht.hasSum⟩,hl⟩

theorem hits_four (P : EdgeMass) : hits P 4 = P 1 2 * P 2 4 := by
  have he : Nat.primeFactors 4 = {2} := Nat.primeFactors_prime_pow
    (by decide : 2 ≠ (0:ℕ)) Nat.prime_two
  rw [hits_primes P (by decide : 1 < 4),he,sum_singleton,show 4 / 2 = (2:ℕ) by decide,
    prime_visit P Nat.prime_two]

theorem flat_limit {Q : EdgeMass} (hq : Kernel Q) (he : Exact flatSix Q) :
    hits Q 4 ≤ 35/64 := by
  have hr (a p : ℕ) (ha : 0 < a) (hp : Nat.Prime p) (h : a*p ≤ 6) :
      ∃ u : ℕ, 0 < u ∧ Q a (a*p) = (u:ℝ)/8 := by
    obtain ⟨u,hu,he'⟩ := he a (a*p) ⟨ha,p,hp,rfl⟩
    exact ⟨u,hu,by simpa only [flatSix,ite_eq_left h,Nat.cast_ofNat] using he'⟩
  obtain ⟨u,_,hu⟩ := hr 1 2 Nat.one_pos Nat.prime_two (by decide)
  obtain ⟨v,hv,hv'⟩ := hr 1 3 Nat.one_pos Nat.prime_three (by decide)
  obtain ⟨w,hw,hw'⟩ := hr 1 5 Nat.one_pos (by decide) (by decide)
  obtain ⟨t,ht,ht'⟩ := he 1 7 ⟨Nat.one_pos,7,by decide,rfl⟩
  have hp : 0 < Q 1 7 := by rw [ht']; norm_num [flatSix]; positivity
  have h1 := (hq.unit 1 Nat.one_pos).summable.sum_le_tsum
    ({2,3,5,7} : Finset ℕ) (fun i _ => hq.nonneg 1 i)
  rw [(hq.unit 1 Nat.one_pos).tsum_eq] at h1
  norm_num only [one_mul] at hu hv' hw'
  norm_num [hu,hv',hw'] at h1
  have h6 : (u:ℝ) < 6 := by
    linarith [show (1:ℝ) ≤ v by exact_mod_cast hv,show (1:ℝ) ≤ w by exact_mod_cast hw]
  have hl : Q 1 2 ≤ 5/8 := by
    rw [hu]
    have hle : u < 6 := by exact_mod_cast h6
    gcongr
    exact_mod_cast (show u ≤ 5 by omega)
  obtain ⟨s,hs,hs'⟩ := hr 2 3 (by decide) Nat.prime_three (by decide)
  have h2 := (hq.unit 2 (by decide)).summable.sum_le_tsum
    ({4,6} : Finset ℕ) (fun i _ => hq.nonneg 2 i)
  rw [(hq.unit 2 (by decide)).tsum_eq] at h2
  norm_num at hs' h2
  have hm : Q 2 4 ≤ 7/8 := by linarith [show (1:ℝ) ≤ s by exact_mod_cast hs]
  rw [hits_four]
  exact (mul_le_mul hl hm (hq.nonneg _ _) (by norm_num)).trans_eq (by norm_num)

theorem slack_not_attained :
    Schedule flatSix ∧ Fits flatSix ∧
      ¬ Guarantees flatSix unitWidth (1 - fee flatSix unitWidth 1) := by
  obtain ⟨hb,hl⟩ := flat_budget
  refine ⟨flat_schedule,unit_budget.mp hb,fun h => ?_⟩
  obtain ⟨P,hp,hh⟩ := constant_steps 2 Nat.prime_two
  obtain ⟨Q,hq,he,hv⟩ := h P hp (fun _ _ => 0)
  have hu := hv 4 (by decide)
  rw [hits_four,show P 1 2 = 1 from hh 1 Nat.one_pos,
    show P 2 4 = 1 from hh 2 (by decide),one_mul,mul_one] at hu
  linarith [flat_limit hq he.exact]

end PrimitiveGrowth.Flow.Caps

end
