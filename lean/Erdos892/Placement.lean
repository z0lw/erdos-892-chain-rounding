module

public import Erdos892.Labels
public import Erdos892.Growth
import Mathlib.Tactic.Linarith

/-!
# Placement at prescribed scales

An upper bound up to a constant is equivalent to being able to
place all the terms within arbitrarily small relative tolerances
at every sufficiently large dilation. The dilation is common to
all the terms. Only the primitive sequence depends on the dilation.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

private theorem prefix_collision {a z : ℕ → ℕ} (ha : Function.Injective a)
    (hs : Set.range a ⊆ Set.range z) (i : ℕ) :
    ∃ j ≤ i, ∃ k ≥ i, a j = z k := by
  by_contra! h
  have hsub : (range (i+1)).image a ⊆ (range i).image z := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨k, he⟩ := hs ⟨j, rfl⟩
    exact mem_image.mpr ⟨k, mem_range.mpr (lt_of_not_ge fun hi =>
      h j (Nat.lt_succ_iff.mp (mem_range.mp hj)) k hi he.symm), he⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ ha, card_range, card_range] at hc
  exact Nat.not_succ_le_self _ hc

/-- Increasing rearrangement preserves increasing lower and upper bounds.
The hypotheses on z are independent of how the z-values are ordered. -/
theorem reorder {z : ℕ → ℕ} (hz : ∀ i, 0 < z i)
    (hd : ∀ i j, z i ∣ z j → i = j) {L U : ℕ → ℝ}
    (hl : Monotone L) (hu : Monotone U)
    (hb : ∀ i, L i ≤ z i ∧ (z i : ℝ) ≤ U i) :
    ∃ a : ℕ → ℕ, IsPrimitiveSeq a ∧ Set.range a = Set.range z ∧
      ∀ i, L i ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ U i := by
  classical
  have hinj : Function.Injective z := fun i j he => hd i j (dvd_of_eq he)
  let p := fun n => n ∈ Set.range z
  have hinf : (Set.ofPred p).Infinite := Set.infinite_range_of_injective hinj
  let a := Nat.nth p
  have hm : StrictMono a := Nat.nth_strictMono hinf
  have he : Set.range a = Set.range z := Nat.range_nth_of_infinite hinf
  have mem (i : ℕ) : ∃ j, z j = a i := he.subset ⟨i, rfl⟩
  refine ⟨a, ⟨hm, ?_, ?_⟩, he, fun i => ⟨?_, ?_⟩⟩
  · intro i
    obtain ⟨j, hj⟩ := mem i
    rw [← hj]
    exact hz j
  · intro i j hne hij
    obtain ⟨r, hr⟩ := mem i
    obtain ⟨s, hs⟩ := mem j
    rw [← hr, ← hs] at hij
    exact hne (hm.injective (hr.symm.trans ((congrArg z (hd r s hij)).trans hs)))
  · obtain ⟨j, hj, k, hk, hjk⟩ := prefix_collision hm.injective he.subset i
    have h : z k ≤ a i := hjk ▸ hm.monotone hj
    exact (hl hk).trans ((hb k).1.trans (Nat.cast_le.mpr h))
  · obtain ⟨j, hj, k, hk, hjk⟩ := prefix_collision hinj he.symm.subset i
    have h : a i ≤ z j := hjk.symm ▸ hm.monotone hk
    exact (Nat.cast_le.mpr h).trans ((hb j).2.trans (hu hj))

/-- A single function works for arbitrary prescribed target locations.
For every sufficiently distant target it preserves the relative accuracy
and reflects divisibility, even between different targets. -/
theorem placement_map {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : 3 ≤ k)
    (he : 15 ≤ ε * k) :
    ∃ F : ℕ → ℝ → ℕ, ∀ n : ℕ, 0 < n → ∀ x : ℝ,
      ((2*k : ℕ) : ℝ)^6 * 16384 * n ≤ x →
      x ≤ (F n x : ℝ) ∧ (F n x : ℝ) ≤ (1+ε)*x ∧
      ∀ m : ℕ, 0 < m → ∀ y : ℝ, ((2*k : ℕ) : ℝ)^6 * 16384 * m ≤ y →
        F n x ∣ F m y → n ∣ m := by
  classical
  obtain ⟨f, hf, href⟩ := squarefree_encoding
  obtain ⟨I, hI, hlab⟩ := dense_square_labels k hk hε he
  let T := ((2*k : ℕ) : ℝ)^6
  have ht : 0 ≤ T := by unfold T; positivity
  have hfpos (n : ℕ) (hn : 0 < n) : (0 : ℝ) < f n :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hf n hn).1)
  have hsel (n : ℕ) (x : ℝ) : ∃ s : ℕ, 0 < n → T * 16384 * n ≤ x →
      s ∈ I ∧ x ≤ (s : ℝ)^2 * f n ∧ (s : ℝ)^2 * f n ≤ (1+ε)*x := by
    by_cases h : 0 < n ∧ T * 16384 * n ≤ x
    · have hp := hfpos n h.1
      have hv : T ≤ x / f n := by
        apply (le_div_iff₀ hp).mpr
        have hsize : (f n : ℝ) ≤ 16384 * n := by exact_mod_cast (hf n h.1).2.1
        exact (mul_le_mul_of_nonneg_left hsize ht).trans (by rw [← mul_assoc]; exact h.2)
      obtain ⟨s, hs, hs1, hs2⟩ := hlab (x / f n) hv
      refine ⟨s, fun _ _ => ⟨hs, (div_le_iff₀ hp).mp hs1, ?_⟩⟩
      rw [← mul_div_assoc] at hs2
      exact (le_div_iff₀ hp).mp hs2
    · exact ⟨0, fun hn hx => (h ⟨hn, hx⟩).elim⟩
  choose s hs using hsel
  refine ⟨fun n x => (s n x)^2 * f n, fun n hn x hx => ?_⟩
  obtain ⟨hi, h1, h2⟩ := hs n x hn hx
  refine ⟨by simpa only [Nat.cast_mul, Nat.cast_pow] using h1,
    by simpa only [Nat.cast_mul, Nat.cast_pow] using h2, ?_⟩
  intro m hm y hy hd
  have hj := (hs m y hm hy).1
  have hpos := hI.1 _ hi
  have hdiv := square_label hpos (hI.1 _ hj) (hf m hm).2.2 hd
  have heq := hI.2 _ hi _ hj hdiv
  change (s n x)^2 * f n ∣ (s m y)^2 * f m at hd
  rw [← heq] at hd
  exact href n m hn hm ((Nat.mul_dvd_mul_iff_left (pow_pos hpos 2)).mp hd)

/-- Simultaneous placement in ordered intervals.
The original primitive sequence and the target may have unrelated spacings. -/
theorem place {a : ℕ → ℕ} (ha : IsPrimitiveSeq a) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (hk : 3 ≤ k) (he : 15 ≤ ε * k) {x : ℕ → ℝ} (hm : Monotone x)
    (h : ∀ i, ((2*k : ℕ) : ℝ)^6 * 16384 * a i ≤ x i) :
    ∃ c : ℕ → ℕ, IsPrimitiveSeq c ∧
      ∀ i, x i ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ (1+ε)*x i := by
  obtain ⟨F, hF⟩ := placement_map hε k hk he
  let z := fun i => F (a i) (x i)
  have hf (i : ℕ) := hF (a i) (ha.2.1 i) (x i) (h i)
  have hz (i : ℕ) : 0 < z i := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    have hi := ha.2.1 i
    have hkp : 0 < k := by omega
    exact lt_of_lt_of_le (by positivity) ((h i).trans (hf i).1)
  have hd (i j : ℕ) (hdv : z i ∣ z j) : i = j := by
    by_contra hne
    exact ha.2.2 i j hne ((hf i).2.2 (a j) (ha.2.1 j) (x j) (h j) hdv)
  obtain ⟨c, hc, -, hb⟩ := reorder hz hd hm (U := fun i => (1+ε)*x i)
    (fun _ _ hij => mul_le_mul_of_nonneg_left (hm hij) (by linarith))
    (fun i => ⟨(hf i).1, (hf i).2.1⟩)
  exact ⟨c, hc, hb⟩

/-- With an explicit upper-bound constant C, every dilation D at least
16384 C (2k)^6 works, where k ≥ 3 and k ε ≥ 15. -/
theorem place_at_scale {a b : ℕ → ℕ} (ha : IsPrimitiveSeq a) (hm : Monotone b)
    {C : ℝ} (hc : 0 < C) (hab : ∀ i, (a i : ℝ) ≤ C * b i)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : 3 ≤ k) (he : 15 ≤ ε * k)
    {D : ℝ} (hD : ((2*k : ℕ) : ℝ)^6 * 16384 * C ≤ D) :
    ∃ c : ℕ → ℕ, IsPrimitiveSeq c ∧
      ∀ i, D * b i ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ (1+ε)*(D*b i) := by
  have hp : 0 ≤ D := le_trans (by positivity) hD
  apply place ha hε k hk he (x := fun i => D * b i)
  · exact fun _ _ hij => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm hij)) hp
  · intro i
    have ht := mul_le_mul_of_nonneg_left (hab i)
      (show (0 : ℝ) ≤ ((2*k : ℕ) : ℝ)^6 * 16384 by positivity)
    rw [← mul_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))

/-- Strengthening of the first answer. The test depends only on b.
For every tolerance the threshold is chosen before the dilation, and one
primitive sequence works simultaneously at every index. -/
theorem tight_placement (b : ℕ → ℕ) (hm : Monotone b) (hp : ∀ i, 0 < b i) :
    Uniform (growthNumber b) ↔
      ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∃ c : ℕ → ℕ, IsPrimitiveSeq c ∧
          ∀ i, D * b i ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ (1+ε)*(D*b i) := by
  rw [← growth_numbers_iff hp]
  constructor
  · rintro ⟨a, ha, C, hc, hab⟩ ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (max (3 : ℝ) (15 / ε))
    have hk' : 3 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk.le)
    have he : 15 ≤ ε * k := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hk.le)
    have hkp : 0 < k := by omega
    exact ⟨_, by positivity, fun _ hD => place_at_scale ha hm hc hab hε k hk' he hD⟩
  · intro h
    obtain ⟨D, hd, hD⟩ := h 1 (by norm_num)
    obtain ⟨c, hc, hu⟩ := hD D le_rfl
    exact ⟨c, hc, (1+1)*D, by positivity, fun i => by
      rw [mul_assoc]
      exact (hu i).2⟩

end PrimitiveGrowth

end
