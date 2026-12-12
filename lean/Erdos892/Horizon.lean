module

public import Erdos892.Packing

/-!
# A test only as large as the input prefix

The deadline at index i may be arbitrarily large. To test h deadlines
one only needs the divisibility order on [1,h]. In the forward direction
merge the desired set with an antichain in the last part of the interval.
This second set is allowed to depend on h. The converse uses compactness
and a single amplification after taking the limit.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

theorem card_of_map {A B : Set ℕ} (hB : Primitive B) {f : ℕ → ℕ} {d : ℕ}
    (hf : ∀ n ∈ A, f n ∈ B ∧ f n ≤ d * n) (hi : Set.InjOn f A) (x : ℕ) :
    (trunc A x).card ≤ (trunc B (d * x)).card := by
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨⟨_, hu⟩, h⟩ := mem_trunc.mp hn
    obtain ⟨hm, hle⟩ := hf n h
    exact mem_trunc.mpr ⟨⟨hB.1 _ hm, hle.trans (Nat.mul_le_mul_left _ hu)⟩, hm⟩
  · exact hi.mono (fun _ h => (mem_trunc.mp h).2)

/-- Merge two sets, with the same (absolute) enlargement for each. -/
theorem merge {A C : Set ℕ} (hA : Primitive A) (hC : Primitive C) :
    ∃ B : Set ℕ, Primitive B ∧
      (∀ x, (trunc A x).card ≤ (trunc B (cost 4 * x)).card) ∧
      ∀ x, (trunc C x).card ≤ (trunc B (cost 4 * x)).card := by
  let sets := fun i : ℕ => if i = 3 then A else C
  let I := {i : ℕ | 2 < i ∧ i ≤ 2 * 2}
  have hs : ∀ i ∈ I, Primitive (sets i) := by
    intro i _
    dsimp [sets]
    split <;> assumption
  obtain ⟨B, F, hB, hF, hinj⟩ := pack (interval_labels 2) hs
  have hboth (i : ℕ) (hi : i ∈ I) (x : ℕ) :
      (trunc (sets i) x).card ≤ (trunc B (cost 4 * x)).card := by
    refine card_of_map hB (f := F i) ?_ ?_ x
    · intro n hn
      obtain ⟨hm, hle⟩ := hF i hi n hn
      exact ⟨hm, hle.trans (Nat.mul_le_mul_right _ (cost_mono hi.2))⟩
    · intro m hm n hn he
      exact (hinj i hi i hi m hm n hn he).2
  refine ⟨B, hB, fun x => ?_, fun x => ?_⟩
  · simpa [sets] using hboth 3 ⟨by decide, by decide⟩ x
  · simpa [sets] using hboth 4 ⟨by decide, by decide⟩ x

theorem interval_count (m : ℕ) :
    (trunc {j : ℕ | m < j ∧ j ≤ 2 * m} (2 * m)).card = m := by
  have he : trunc {j : ℕ | m < j ∧ j ≤ 2 * m} (2 * m) = Ioc m (2 * m) := by
    ext j
    simp only [mem_trunc, Set.mem_ofPred_eq, mem_Ioc]
    omega
  rw [he, Nat.card_Ioc]
  omega

/-- A terminal antichain of odd numbers supplies at least h/4 elements.
We retain the even images strictly below h, so equality at h/2 is safe. -/
theorem cap_horizon {A : Set ℕ} (hA : Primitive A) (h : ℕ) (hh : 0 < h) :
    ∃ B : Set ℕ, Primitive B ∧ ∀ x : ℕ,
      min h (trunc A x).card ≤ 4 * (trunc B (min (2 * x) h)).card := by
  classical
  let B := {y : ℕ | (∃ a ∈ A, y = 2 * a ∧ y < h) ∨
    (y % 2 = 1 ∧ h ≤ 2 * y ∧ y ≤ h)}
  have hp : Primitive B := by
    constructor
    · intro y hy
      rcases hy with ⟨a, ha, rfl, _⟩ | ⟨ho, _, _⟩
      · exact Nat.mul_pos (by decide) (hA.1 a ha)
      · omega
    · intro y hy z hz hd
      rcases hy with ⟨a, ha, rfl, _⟩ | ⟨ho, hlo, _⟩ <;>
        rcases hz with ⟨b, hb, rfl, hhi⟩ | ⟨ho', _, hhi⟩
      · exact congrArg (2 * ·) (hA.2 _ ha _ hb ((Nat.mul_dvd_mul_iff_left (by decide)).mp hd))
      · have he := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 2 a).trans hd)
        omega
      · exact (Nat.eq_of_dvd_of_lt_two_mul (Nat.mul_pos (by decide) (hA.1 b hb)).ne'
          hd (by omega)).symm
      · apply Eq.symm
        apply Nat.eq_of_dvd_of_lt_two_mul (by omega) hd
        by_contra! he
        omega
  have hc : h ≤ 4 * (trunc B h).card := by
    let j (a : ℕ) := 2 * ((h - 1) / 2 - a) + 1
    have hmap : Set.MapsTo j (↑(range ((h + 3) / 4))) (↑(trunc B h)) := by
      intro a ha
      have hl := mem_range.mp ha
      apply mem_coe.mpr
      apply mem_trunc.mpr
      refine ⟨?_, Or.inr ?_⟩ <;> dsimp [j] <;> omega
    have hinj : Set.InjOn j (↑(range ((h + 3) / 4))) := by
      intro a ha b hb he
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      dsimp [j] at he
      omega
    have hl := card_le_card_of_injOn j hmap hinj
    rw [card_range] at hl
    omega
  refine ⟨B, hp, fun x => ?_⟩
  rcases lt_or_ge (2 * x) h with hx | hx
  · rw [min_eq_left hx.le]
    have hmap : Set.MapsTo (2 * ·) (↑(trunc A x)) (↑(trunc B (2 * x))) := by
      intro a ha
      obtain ⟨⟨hl, hu⟩, hm⟩ := mem_trunc.mp ha
      change 2 * a ∈ trunc B (2 * x)
      exact mem_trunc.mpr ⟨⟨by omega, by omega⟩, Or.inl ⟨a, hm, rfl, by omega⟩⟩
    have hinj : Set.InjOn (2 * ·) (↑(trunc A x)) := by
      intro a _ b _ he
      change 2 * a = 2 * b at he
      omega
    have hl := card_le_card_of_injOn (2 * ·) hmap hinj
    omega
  · rw [min_eq_right hx]
    exact (min_le_left _ _).trans hc
/-- Replacing an exact count requirement by a fixed positive fraction
does not change growth realizability. -/
theorem majorant_of_fraction {b : ℕ → ℕ} {D : ℕ} (hd : 0 < D)
    {c : ℝ} (hc : 0 < c) (h : Meets (fun i => D * b i) (fun i => c * ((i : ℝ) + 1))) :
    HasMajorant b := by
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hp : (0 : ℝ) < m := (one_div_pos.mpr hc).trans hm
  have hm' : 0 < m := by exact_mod_cast hp
  have hcm : (1 : ℝ) ≤ m * c := ((div_lt_iff₀ hc).mp hm).le
  obtain ⟨B, hB, hb⟩ := amplify hA m
  let K := cost (2 * m) * D
  have hK : 0 < K := Nat.mul_pos (cost_pos (by omega)) hd
  have him (i : ℕ) : i + 1 ≤ (trunc B (K * b i)).card := by
    have ha' : c * ((i : ℝ) + 1) ≤ ((trunc A (D * b i)).card : ℝ) := ha i
    have hnat : i + 1 ≤ m * (trunc A (D * b i)).card := by
      have hreal : (i : ℝ) + 1 ≤ (m : ℝ) * (trunc A (D * b i)).card := by
        calc
          _ ≤ (m * c) * ((i : ℝ) + 1) :=
            le_mul_of_one_le_left (by positivity) hcm
          _ = m * (c * ((i : ℝ) + 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ha' hp.le
      exact_mod_cast hreal
    dsimp [K]
    rw [mul_assoc]
    exact hnat.trans (hb _)
  obtain ⟨a, hprim, hu⟩ := sequence_of_lower hB him
  exact growth_iff_nat.mpr ⟨a, hprim, K, hK, hu⟩

end PrimitiveGrowth

end
