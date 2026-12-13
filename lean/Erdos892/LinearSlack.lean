module

public import Erdos892.PrimeBlocks
public import Erdos892.CapComparison
public import Erdos892.RootRigidity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform domination linear in the unused first-row mass
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

variable {D W : ℕ → ℕ} {P Q : EdgeMass} {m a n : ℕ}

/-- A single comparison factor for all real walks and all choices of residues. -/
def Guarantees (D W : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ P, Kernel P → ∀ z : Table, ∃ Q, Kernel Q ∧ Coded D W z Q ∧
    ∀ n, 0 < n → c * hits P n ≤ hits Q n

theorem second_room :
    ∃ d : ℝ, 0 < d ∧ ∀ D W, Schedule D → Schedule W → Budget D W →
      d ≤ 1 - fee D W 2 := by
  obtain ⟨k,hk,hi⟩ := group_indices
  refine ⟨1/((k:ℝ)+1),by positivity,fun D W h hw hf => ?_⟩
  have hh := grouped_fee hk hi h hw.mono hf
  have hr := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) k) (hf.lt_one h Nat.one_pos).le
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem uniform_potential {d : ℝ} (hd : 0 < d)
    (h : Schedule D) (hf : Budget D W) (hd2 : d ≤ 1 - fee D W 2) (m : ℕ) :
    (d^2)^m ≤ potential D W m 2 := by
  rw [← card_range m,← prod_const, card_range]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg d) (fun i _ => ?_)
  exact pow_le_pow_left₀ hd.le (hd2.trans
    (sub_le_sub_left (hf.anti h (by decide : 0 < 2) (Nat.le_mul_of_pos_left _
      (pow_pos (by decide : 0 < (2:ℕ)) i))) _)) 2

theorem first_factor (h : Schedule D) (hw : Schedule W) (hf : Budget D W)
    (hm : ∀ a, 0 < a → 2 * fee D W (2^m*a) ≤ fee D W a) :
    Guarantees D W (potential D W m 2 * (1 - fee D W 1)) := by
  let V (a : ℕ) := if a = 1 then potential D W m 2 * (1 - fee D W 1) else potential D W m a
  have hr := sub_pos.mpr (hf.lt_one h Nat.one_pos)
  have hv (a : ℕ) (ha : 0 < a) : 0 ≤ V a := by
    dsimp [V]
    split
    · exact (mul_pos (potential_pos h hf m (by decide)) hr).le
    · exact (potential_pos h hf m ha).le
  have hu (a : ℕ) (ha : 0 < a) : V a ≤ 1 := by
    dsimp [V]
    split
    · exact (mul_le_of_le_one_right (potential_pos h hf m (by decide)).le
        (sub_le_self _ (fee_nonneg _ _ _))).trans (potential_le h hf m (by decide))
    · exact potential_le h hf m ha
  have hs (a n : ℕ) (har : Arc a n) : V a ≤ V n * (1-fee D W a) := by
    have hx : 1 < n := lt_of_le_of_lt har.1 har.lt
    simp only [V,ite_eq_right (ne_of_gt hx)]
    split
    · rename_i he
      subst a
      exact mul_le_mul_of_nonneg_right (potential_mono h hf m (by decide) hx) hr.le
    · exact step h hf har (hm a har.1)
  intro P hp z
  obtain ⟨Q,hq,hc,hle⟩ := cap_rows h hw hf hp z
  refine ⟨Q,hq,hc,fun n hn => ?_⟩
  have hx := compare_potential hv hs hp hq hle n hn
  have he : V 1 = potential D W m 2 * (1 - fee D W 1) := by simp [V]
  rw [he] at hx
  exact hx.trans (mul_le_of_le_one_left (hq.hits_nonneg _) (hu _ hn))

/-- The absolute constant is fixed before both schedules, the walk
and the assignment of numerator residues. -/
theorem linear_guarantee :
    ∃ c : ℝ, 0 < c ∧ ∀ D W, Schedule D → Schedule W → Budget D W →
      Guarantees D W (c * (1 - fee D W 1)) := by
  obtain ⟨d,hd,hh⟩ := second_room
  obtain ⟨m,hm⟩ := prime_pair
  refine ⟨(d^2)^m,by positivity,fun D W h hw hf P hp z => ?_⟩
  have ht (a) (ha : 0 < a) := pair_halves h hw.mono hf hm ha
  obtain ⟨Q,hq,hc,hl⟩ := first_factor h hw hf ht P hp z
  refine ⟨Q,hq,hc,fun n hn => le_trans ?_ (hl n hn)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (uniform_potential hd h hf (hh _ _ h hw hf) m)
    (sub_nonneg.mpr (hf.lt_one h Nat.one_pos).le)) (hp.hits_nonneg n)

theorem constant_steps (p : ℕ) (hp : p.Prime) :
    ∃ P, Kernel P ∧ ∀ a, 0 < a → P a (a*p) = 1 := by
  let P : EdgeMass := fun a n => if 0 < a then (if n = a*p then 1 else 0) else 0
  refine ⟨P,⟨?_,?_,?_⟩,?_⟩
  · intro a n
    dsimp [P]
    split_ifs <;> simp
  · intro a n hn
    dsimp [P]
    split
    · rename_i h
      exact ite_eq_right fun (he : n = a*p) => hn ⟨h,p,hp,he.symm⟩
    · rfl
  · intro a ha
    simpa only [P,ite_eq_left ha] using (hasSum_ite_eq (a*p) (1:ℝ))
  · exact fun a ha => by simp [P,ha]

theorem concentrate (p : ℕ) (hp : p.Prime) :
    ∃ P, Kernel P ∧ hits P p = 1 := by
  obtain ⟨P,hP,h⟩ := constant_steps p hp
  exact ⟨P,hP,by rw [prime_visit P hp]; simpa only [one_mul] using h 1 Nat.one_pos⟩

theorem room_upper (h : Schedule D) (hf : Budget D W) (hq : Kernel Q)
    (hc : Coded D W (fun _ _ => 0) Q) (i : ℕ) :
    hits Q (primeAt i) ≤ 1 - fee D W 1 + cost D W 1 i := by
  have hh := ((primes_reindex (Q 1)).mpr (root_distribution hq)).sub (hf.row h Nat.one_pos)
  have hl (j : ℕ) : 0 ≤ Q 1 (primeAt j) - cost D W 1 j := by
    have hp := primeAt_prime j
    obtain ⟨u,hu,_,he⟩ := hc 1 _ Nat.one_pos hp
    rw [one_mul] at he
    have hp' : 0 < D (primeAt j) := h.pos _ hp.pos
    have hn : Q 1 (primeAt j) ≠ 0 := he.trans_ne (by positivity)
    have hx := (zero_minimum hc _ hp).resolve_left hn
    simpa only [sub_nonneg,cost,one_mul] using hx
  rw [prime_visit Q (primeAt_prime i), ← sub_le_iff_le_add]
  exact (hh.summable.le_tsum i (fun j _ => hl j)).trans_eq hh.tsum_eq

/-- A guarantee holding uniformly over the original kernel and the message
cannot exceed the unused fraction of the first row. -/
theorem guarantee_le (h : Schedule D) (hf : Budget D W) {c : ℝ}
    (hc : Guarantees D W c) : c ≤ 1 - fee D W 1 := by
  have ht := ((hf.row h Nat.one_pos).summable.tendsto_atTop_zero).const_add (1 - fee D W 1)
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  refine Filter.Eventually.of_forall (fun i => ?_)
  obtain ⟨P,hp,he⟩ := concentrate _ (primeAt_prime i)
  obtain ⟨Q,hq,hz,hh⟩ := hc P hp (fun _ _ => 0)
  have hu := hh _ (primeAt_prime i).pos
  rw [he,mul_one] at hu
  exact hu.trans (room_upper h hf hq hz i)

end PrimitiveGrowth.Flow.Caps

end
