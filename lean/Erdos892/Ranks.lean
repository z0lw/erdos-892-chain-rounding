module

public import Erdos892.Exact
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Minimum prime labels and counting by cofactors

This file proves the finite combinatorial transfer in the proof of the
rank allocation proposition. It does not use or assume a density theorem.
The label zero designates an unmarked prime.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace PrimitiveGrowth.RankLabels

/-- The minimum positive label of a prime divisor is the rank Ω(n). -/
def selected (L : ℕ → ℕ) : Set ℕ :=
  {n | 0 < n ∧ (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 0 < L q ∧ L q = Ω n) ∧
    ∀ q : ℕ, q.Prime → q ∣ n → 0 < L q → Ω n ≤ L q}

theorem primitive_selected (L : ℕ → ℕ) : Primitive (selected L) := by
  refine ⟨fun _ hn => hn.1, ?_⟩
  intro m hm n hn hmn
  obtain ⟨q, hq, hqm, hpos, hlabel⟩ := hm.2.1
  have le : Ω n ≤ Ω m := hlabel ▸ hn.2.2 q hq (dvd_trans hqm hmn) hpos
  obtain ⟨k, rfl⟩ := hmn
  have hk : k ≠ 0 := right_ne_zero_of_mul hn.1.ne'
  rw [cardFactors_mul hm.1.ne' hk] at le
  have hk0 : Ω k = 0 := by omega
  have hk1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp hk0).resolve_left hk
  rw [hk1, mul_one]

/-- No prime divisor has positive label at most d. -/
def avoids (L : ℕ → ℕ) (d m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → 0 < L p → d < L p

theorem mul_mem {L : ℕ → ℕ} {d m q : ℕ} (hm : 0 < m)
    (ha : avoids L d m) (hq : q.Prime) (hl : L q = Ω m + 1) (hd : L q ≤ d) :
    q*m ∈ selected L := by
  have he : Ω (q*m) = L q := by
    rw [cardFactors_mul hq.ne_zero hm.ne', cardFactors_eq_one_iff_prime.mpr hq, hl, add_comm]
  refine ⟨mul_pos hq.pos hm, ⟨q, hq, dvd_mul_right _ _, hl ▸ Nat.succ_pos _, he.symm⟩,
    fun p hp hpd hpl => ?_⟩
  rw [he]
  rcases hp.dvd_mul.mp hpd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]
  · exact hd.trans (ha p hp h hpl).le

theorem product_unique {L : ℕ → ℕ} {d m n q p : ℕ} (ha : avoids L d n)
    (hq : q.Prime) (hp : p.Prime) (h0 : 0 < L q) (h1 : L q ≤ d)
    (he : q*m = p*n) : m = n ∧ q = p := by
  have h : q ∣ p*n := he ▸ dvd_mul_right q m
  have heq : q = p := by
    rcases hq.dvd_mul.mp h with hd | hd
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    · exact False.elim ((not_lt_of_ge h1) (ha q hq hd h0))
  subst p
  exact ⟨Nat.mul_left_cancel hq.pos he, rfl⟩

/-- Count in (lo,hi] instead of the full prefix, so earlier points can
    be added without double counting. -/
noncomputable def between (L : ℕ → ℕ) (lo hi : ℕ) : Finset ℕ :=
  (trunc (selected L) hi).filter (lo < ·)

def marked (L : ℕ → ℕ) (E : ℕ → Finset ℕ) (m : ℕ) : Finset ℕ :=
  (E m).filter (fun q => L q = Ω m + 1)

/-- Count actual marked choices by product, using the unique
    representation with one marked factor. -/
theorem marked_count {L : ℕ → ℕ} {lo hi d : ℕ} {M : Finset ℕ}
    {E : ℕ → Finset ℕ}
    (hM : ∀ m ∈ M, 0 < m ∧ avoids L d m ∧ Ω m + 1 ≤ d)
    (hE : ∀ m ∈ M, ∀ q ∈ E m, Nat.Prime q ∧ lo < q*m ∧ q*m ≤ hi) :
    ∑ m ∈ M, (marked L E m).card ≤ (between L lo hi).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun z : (m : ℕ) × ℕ => z.snd * z.fst)
  · rintro ⟨m, q⟩ hx
    obtain ⟨hm, hq⟩ := mem_sigma.mp hx
    obtain ⟨hq, hl⟩ := mem_filter.mp hq
    obtain ⟨hp, ha, hd⟩ := hM m hm
    obtain ⟨hpr, hlow, hup⟩ := hE m hm q hq
    exact mem_filter.mpr ⟨mem_trunc.mpr ⟨⟨mul_pos hpr.pos hp, hup⟩,
      mul_mem hp ha hpr hl (hl.le.trans hd)⟩, hlow⟩
  · rintro ⟨m, q⟩ hx ⟨n, p⟩ hy he
    obtain ⟨hm, hq⟩ := mem_sigma.mp hx
    obtain ⟨hn, hp⟩ := mem_sigma.mp hy
    obtain ⟨hq, hl⟩ := mem_filter.mp hq
    obtain ⟨hp, _⟩ := mem_filter.mp hp
    obtain ⟨rfl, rfl⟩ := product_unique (hM n hn).2.1 (hE m hm q hq).1
      (hE n hn p hp).1 (hl.symm ▸ Nat.succ_pos _) (hl.le.trans (hM m hm).2.2) he
    rfl


private abbrev Pair := (_ : ℕ) × ℕ

/-- Change from integers and their usable prime divisors to cofactors
    and primes. No condition on the labels of the counted divisors
    remains after replacing the row counts by their lower estimates. -/
theorem regroup {M G : Finset ℕ} {P E : ℕ → Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (hG : ∀ n ∈ G, 0 < n ∧ ∀ q ∈ P n,
      Nat.Prime q ∧ q ∣ n ∧ n / q ∈ M ∧ q ∈ E (n / q)) :
    ∑ n ∈ G, w (Ω n) * (P n).card ≤
    ∑ m ∈ M, w (Ω m + 1) * (E m).card := by
  let f : Pair → Pair := fun z => ⟨z.fst / z.snd, z.snd⟩
  have e (z : Pair) (hz : z ∈ G.sigma P) :
      (f z).snd * (f z).fst = z.fst := by
    obtain ⟨hn, hq⟩ := mem_sigma.mp hz
    exact Nat.mul_div_cancel' ((hG _ hn).2 _ hq).2.1
  have hj : Set.InjOn f (G.sigma P : Set Pair) := by
    intro z hz y hy he
    have h := e z hz
    rw [he, e y hy] at h
    have ht := congrArg (fun t : Pair => t.snd) he
    exact Sigma.ext h.symm (heq_of_eq ht)
  have hs : (G.sigma P).image f ⊆ M.sigma E := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hn, hq⟩ := mem_sigma.mp hy
    exact mem_sigma.mpr ((hG _ hn).2 _ hq).2.2
  have h := sum_le_sum_of_injOn (f := fun z : Pair => w (Ω z.fst))
    (g := fun z : Pair => w (Ω z.fst + 1)) f hj hs (by
      intro z hz
      obtain ⟨hn, hq⟩ := mem_sigma.mp hz
      obtain ⟨hpos, hd⟩ := hG _ hn
      obtain ⟨hq', hdq, _⟩ := hd _ hq
      have hp : 0 < (f z).fst := Nat.div_pos (Nat.le_of_dvd hpos hdq) hq'.pos
      have hΩ : Ω z.fst = Ω (f z).fst + 1 := by
        calc
          Ω z.fst = Ω ((f z).snd * (f z).fst) := congrArg (fun a => Ω a) (e z hz).symm
          _ = Ω (f z).fst + 1 := by
            rw [cardFactors_mul hq'.ne_zero hp.ne',
              cardFactors_eq_one_iff_prime.mpr hq', add_comm]
      exact le_of_eq (congrArg w hΩ)) (fun _ _ _ => hw _)
  simpa only [sum_sigma, sum_const, nsmul_eq_mul, mul_comm] using h

/-- A finite lower bound for an entire interval. The hypothesis on each
    row is the periodic prime allocation estimate. G and P encode exactly
    the terms retained from the regrouped sum. -/
theorem transfer {L : ℕ → ℕ} {lo hi d : ℕ} {M G : Finset ℕ}
    {P E : ℕ → Finset ℕ} {w err : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (hM : ∀ m ∈ M, 0 < m ∧ avoids L d m ∧ Ω m + 1 ≤ d)
    (hE : ∀ m ∈ M, ∀ q ∈ E m, Nat.Prime q ∧ lo < q*m ∧ q*m ≤ hi)
    (hrow : ∀ m ∈ M, w (Ω m + 1) * (E m).card ≤ (marked L E m).card + err m)
    (hG : ∀ n ∈ G, 0 < n ∧ ∀ q ∈ P n,
      Nat.Prime q ∧ q ∣ n ∧ n / q ∈ M ∧ q ∈ E (n / q)) :
    ∑ n ∈ G, w (Ω n) * (P n).card ≤
        ((between L lo hi).card : ℝ) + ∑ m ∈ M, err m := by
  have h : ∑ m ∈ M, ((marked L E m).card : ℝ) ≤ (between L lo hi).card := by
    exact_mod_cast marked_count hM hE
  refine (regroup hw hG).trans ((sum_le_sum hrow).trans ?_)
  rw [sum_add_distrib]
  exact add_le_add_left h _

end PrimitiveGrowth.RankLabels
