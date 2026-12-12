module
import all Erdos892.PhalGemini
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A squarefree encoding reflecting divisibility

This module uses the canonical factorization and prime assignment in
Phal and Gemini, *Primitive majorants of integer sequences without
nontrivial greatest common divisors*, Sections 3 and 5, especially Theorem 5.2. The local port
is in PhalGemini.lean. We use Lean's import-all mode for the internal
lemmas of that proof, leaving the upstream visibility unchanged.

The new statement works on all positive integers at once. It need not
preserve divisibility. To reflect divisibility, it suffices to recover
the *weight* of a tag and the untagged quotient.
-/

open Finset Erdos892

namespace PrimitiveGrowth

private lemma tag_finite (u : ℕ) : {γ | ValidTag γ ∧ tagPrime γ ∈ u.primeFactors}.Finite := by
  apply Set.Finite.of_injOn (f := tagPrime) _ _ u.primeFactors.finite_toSet
  · exact fun _ h => h.2
  · exact fun _ h _ h' => tagPrime_inj h.1 h'.1

/-- Encode all factors except the unreserved squarefree ones in one prime.
The weight of that prime times the remaining factor recovers the input. -/
private theorem representation (n : ℕ) (hn : 0 < n) :
    ∃ γ v : ℕ, ValidTag γ ∧ tagWt γ * v = n ∧ Squarefree v ∧
      ∀ δ, ValidTag δ → ¬tagPrime δ ∣ v := by
  classical
  obtain ⟨he, hs, hd, hu, hsq, _⟩ := canonical_triple hn
  let i : I₀ := ⟨(partSmooth n, partSqfull n, .unit), hs, hd, trivial⟩
  let u := partSqfree n
  have hu0 : u ≠ 0 := Nat.ne_of_gt hu
  have hw : W₀ i * u = n := by
    simpa only [W₀, i, u, LayerTag.wt, mul_one] using he
  let S := (tag_finite u).toFinset
  have mem (δ : ℕ) : δ ∈ S ↔ ValidTag δ ∧ tagPrime δ ∈ u.primeFactors :=
    (tag_finite u).mem_toFinset
  let d := ∏ δ ∈ S, tagPrime δ
  have hdv : d ∣ u :=
    prod_distinct_primes_dvd
      (fun δ h => (tagPrime_spec ((mem δ).mp h).1).2.1)
      (fun δ h ε h' => tagPrime_inj ((mem δ).mp h).1 ((mem ε).mp h').1)
      (fun δ h => (Nat.mem_primeFactors.mp ((mem δ).mp h).2).2.1)
  have htag : ∃ γ, ValidTag γ ∧ tagWt γ = W₀ i * d := by
    by_cases h : S.Nonempty
    · exact ⟨mkStepTag i S, validTag_step i h fun δ hδ => ((mem δ).mp hδ).1⟩
    · have hd1 : d = 1 := by simp [d, not_nonempty_iff_eq_empty.mp h]
      rw [hd1, mul_one]
      exact ⟨mkBaseTag i, validTag_base i⟩
  obtain ⟨γ, hv, hγ⟩ := htag
  have hdu : d * (u / d) = u := Nat.mul_div_cancel' hdv
  refine ⟨γ, u / d, hv, ?_, hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdv), ?_⟩
  · rw [hγ, mul_assoc, hdu, hw]
  · intro δ hδ hdiv
    have hpr := (tagPrime_spec hδ).2.1
    have hsu : tagPrime δ ∣ u := hdiv.trans (Nat.div_dvd_of_dvd hdv)
    have hmem : δ ∈ S := (mem δ).mpr ⟨hδ, Nat.mem_primeFactors.mpr ⟨hpr, hsu, hu0⟩⟩
    have hsd : tagPrime δ ∣ d := dvd_prod_of_mem tagPrime hmem
    have hsqdiv : tagPrime δ * tagPrime δ ∣ u :=
      hdu ▸ mul_dvd_mul hsd hdiv
    exact hpr.not_isUnit (hsq _ hsqdiv)

/-- A uniform, linearly bounded, divisibility-reflecting injection of
all positive integers into the squarefree integers. -/
public theorem squarefree_encoding :
    ∃ f : ℕ → ℕ,
      (∀ n : ℕ, 0 < n → 1024 * n < f n ∧ f n ≤ 16384 * n ∧ Squarefree (f n)) ∧
      ∀ m n : ℕ, 0 < m → 0 < n → f m ∣ f n → m ∣ n := by
  classical
  have hrep : ∀ n : ℕ, ∃ γ v : ℕ, 0 < n → ValidTag γ ∧ tagWt γ * v = n ∧
      Squarefree v ∧ ∀ δ, ValidTag δ → ¬tagPrime δ ∣ v := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨γ, v, h⟩ := representation n hn
      exact ⟨γ, v, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose γ v hv using hrep
  refine ⟨fun n => tagPrime (γ n) * v n, ?_, ?_⟩
  · intro n hn
    obtain ⟨hg, he, hs, hr⟩ := hv n hn
    obtain ⟨_, hp, hl, hu⟩ := tagPrime_spec hg
    have hvp : 0 < v n := Nat.pos_of_ne_zero hs.ne_zero
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_assoc, he] using Nat.mul_lt_mul_of_pos_right hl hvp
    · simpa only [mul_assoc, he] using Nat.mul_le_mul_right (v n) hu
    · exact (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr (hr _ hg))).mpr
        ⟨hp.squarefree, hs⟩
  · intro m n hm hn hdiv
    obtain ⟨hmv, hme, _, _⟩ := hv m hm
    obtain ⟨hnv, hne, _, hnr⟩ := hv n hn
    have hp := (tagPrime_spec hmv).2.1
    have hpd : tagPrime (γ m) ∣ tagPrime (γ n) * v n :=
      (dvd_mul_right _ _).trans hdiv
    have hpp : tagPrime (γ m) ∣ tagPrime (γ n) :=
      (hp.dvd_mul.mp hpd).resolve_right (hnr _ hmv)
    have he : γ n = γ m :=
      tagPrime_inj hnv hmv (((tagPrime_spec hnv).2.1.dvd_iff_eq hp.ne_one).mp hpp)
    change tagPrime (γ m) * v m ∣ tagPrime (γ n) * v n at hdiv
    rw [he] at hdiv hne
    have hd := Nat.mul_dvd_mul_left (tagWt (γ m)) ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv)
    rwa [hme, hne] at hd

end PrimitiveGrowth
