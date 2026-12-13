module

public import Erdos892.PeakParameters
public import Erdos892.Numbers
import Mathlib.Tactic.Linarith

/-!
# A linear criterion for prescribed density

The variables f and z live on the integers from 1 to the final cutoff.
The predicate below only uses entries at these finitely many indices.
The implication from a positive uniform fractional bound to a single
primitive set uses PeakLP.round_peaks and compactness of binary choices.

The density criterion has a prior proof by Cinna Davis's project, *When
can a primitive set be dense at prescribed scales?* (December 2026).
The elementary divisor sieve, weighted transfer and square labels in
this proof replace its estimates and use of marking primes.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.PeakLP

def Feasible (N : ℕ) (f z : ℕ → ℝ) : Prop :=
  (∀ n ∈ Icc 1 N, 0 ≤ f n ∧ f n ≤ z n ∧ z n ≤ 1) ∧
  (∀ a b : ℕ, 0 < a → a < b → b ≤ N → a ∣ b → z a + f b ≤ z b)

/-- A single positive number δ works for every finite prefix.
    No integer rounding variables occur. -/
def Test (X : ℕ → ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℕ, ∃ f z : ℕ → ℝ, Feasible (X l) f z ∧
    ∀ i ≤ l, δ * X i ≤ ∑ n ∈ Icc 1 (X i), f n

theorem extend {N : ℕ} {f z : ℕ → ℝ} (h : Feasible N f z) :
    ∃ f' z' : ℕ → ℝ, Plan f' z' ∧ ∀ x ≤ N,
        ∑ n ∈ Icc 1 x, f n = ∑ n ∈ Icc 1 x, f' n := by
  let f' (n : ℕ) := if n ≤ N then f n else 0
  let z' (n : ℕ) := if n ≤ N then z n else 1
  refine ⟨f',z',⟨?_,?_⟩,?_⟩
  · intro n hn
    by_cases hN : n ≤ N
    · simp only [f',z',ite_eq_left hN]
      exact h.1 n (mem_Icc.mpr ⟨hn,hN⟩)
    · simp [f',z',hN]
  · intro a b ha hl hd
    by_cases hb : b ≤ N
    · simp only [f',z',ite_eq_left hb,ite_eq_left (hl.le.trans hb)]
      exact h.2 a b ha hl hb hd
    · simp only [f',z',ite_eq_right hb,add_zero]
      split
      · rename_i h'
        exact (h.1 a (mem_Icc.mpr ⟨ha,h'⟩)).2.2
      · exact le_rfl
  · intro x hx
    exact sum_congr rfl fun n hn => (ite_eq_left ((mem_Icc.mp hn).2.trans hx)).symm

theorem from_set {A : Set ℕ} (hA : Primitive A) :
    ∃ f z : ℕ → ℝ, Plan f z ∧ ∀ x : ℕ,
       (∑ n ∈ Icc 1 x, f n) = ((trunc A x).card : ℝ) := by
  classical
  let f (n : ℕ) : ℝ := if n ∈ A then 1 else 0
  let z (n : ℕ) : ℝ := if ∃ a ∈ A, a ∣ n then 1 else 0
  refine ⟨f,z,⟨?_,?_⟩,?_⟩
  · intro n _
    by_cases hn : n ∈ A
    · have h : ∃ a ∈ A, a ∣ n := ⟨n,hn,dvd_refl _⟩
      simp [z,f,h,hn]
    · unfold f z
      simp only [ite_eq_right hn]
      split <;> simp
  · intro a b ha hl hd
    by_cases hb : b ∈ A
    · have h : ¬∃ t ∈ A, t ∣ a := by
        rintro ⟨t,ht,hd'⟩
        have he := hA.2 t ht b hb (hd'.trans hd)
        exact hl.not_ge (he ▸ Nat.le_of_dvd ha hd')
      have h' : ∃ t ∈ A, t ∣ b := ⟨b,hb,dvd_refl b⟩
      simp [z,f,h,h',hb]
    · have h : (∃ t ∈ A, t ∣ a) → ∃ t ∈ A, t ∣ b :=
        fun ⟨t,ht,h'⟩ => ⟨t,ht,h'.trans hd⟩
      by_cases h' : ∃ t ∈ A, t ∣ a
      · simp [z,f,h',h h',hb]
      · simp only [z,f,ite_eq_right h',ite_eq_right hb,zero_add]
        split <;> simp
  · intro x
    simp only [f, trunc, sum_boole]

theorem necessary {X : ℕ → ℕ} (h : DenseAt X) : Test X := by
  obtain ⟨A,hA,c,hp,hc⟩ := h
  obtain ⟨f,z,hf,he⟩ := from_set hA
  refine ⟨c,hp,fun l => ⟨f,z,⟨fun n hn => hf.box n (mem_Icc.mp hn).1,
    fun a b ha hlt _ hd => hf.step a b ha hlt hd⟩,?_⟩⟩
  intro i _
  exact (hc i).le.trans_eq (he _).symm

theorem sufficient {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 2 ≤ X i)
    (h : Test X) : DenseAt X := by
  obtain ⟨δ,hd,h⟩ := h
  obtain ⟨c,hc,hr⟩ := round_peaks hd
  have hfin (l : ℕ) : ∃ A : Set ℕ, Primitive A ∧
      ∀ i ≤ l, c * X i ≤ ((trunc A (X i)).card : ℝ) := by
    obtain ⟨f,z,hf,hq⟩ := h l
    obtain ⟨f',z',he,heq⟩ := extend hf
    obtain ⟨A,ha,hh⟩ := hr f' z' he
    exact ⟨A,ha,fun i hi =>
      hh _ (hp i) ((hq i hi).trans_eq (heq _ (hm hi)))⟩
  obtain ⟨A,hA,hc'⟩ := PrimitiveGrowth.compact (X := X) (q := fun i => c * X i) hfin
  refine ⟨A,hA,c/2,half_pos hc,fun i => ?_⟩
  have hx : (0:ℝ) < X i := by exact_mod_cast (show 0 < X i by have := hp i; omega)
  exact (mul_lt_mul_of_pos_right (half_lt_self hc) hx).trans_le (hc' i)

/-- The input may have repetitions. Every cutoff must be at least 2. -/
theorem criterion {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 2 ≤ X i) :
    DenseAt X ↔ Test X := ⟨necessary,sufficient hm hp⟩

theorem dyadic_criterion (n : ℕ → ℕ) (hn : StrictMono n) (hp : ∀ i, 0 < n i) :
    DenseAt (dyadic n) ↔ Test (dyadic n) := by
  apply criterion (dyadic_mono hn.monotone)
  intro i
  simpa [dyadic] using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ n i from hp i)

/-- The usual 2N+1 variable program, capped at t = 1. -/
noncomputable def score (X : ℕ → ℕ) (l : ℕ) : ℝ :=
  level fun t => ∃ f z : ℕ → ℝ, Feasible (X l) f z ∧
    ∀ i ≤ l, t * X i ≤ ∑ n ∈ Icc 1 (X i), f n

theorem uniform_score {X : ℕ → ℕ} (h : Test X) : Uniform (score X) := by
  obtain ⟨δ,hδ,h⟩ := h
  have hp := lt_min hδ zero_lt_one
  refine ⟨min δ 1,hp,fun l => le_level hp (min_le_right _ _) ?_⟩
  obtain ⟨f,z,hf,hq⟩ := h l
  exact ⟨f,z,hf,fun i hi =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (hq i hi)⟩

theorem test_of_often {X : ℕ → ℕ} (hm : Monotone X) (h : Often (score X)) : Test X := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/2,half_pos hc,fun l => ?_⟩
  obtain ⟨k,hlk,hk⟩ := h l
  unfold score at hk
  obtain ⟨t,ht,_,f,z,hf,hq⟩ := trial_of_level hc hk
  refine ⟨f,z,⟨?_,?_⟩,?_⟩
  · exact fun n hn => hf.1 n (Icc_subset_Icc_right (hm hlk) hn)
  · exact fun a b ha hlt hb => hf.2 a b ha hlt (hb.trans (hm hlk))
  · exact fun i hi => (mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg _)).trans
      (hq i (hi.trans hlk))

theorem score_criterion {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 2 ≤ X i) :
    DenseAt X ↔ Uniform (score X) :=
  ⟨fun h => uniform_score (necessary h),fun h => sufficient hm hp (test_of_often hm h.often)⟩

theorem often_criterion {X : ℕ → ℕ} (hm : Monotone X) (hp : ∀ i, 2 ≤ X i) :
    DenseAt X ↔ Often (score X) :=
  ⟨fun h => (uniform_score (necessary h)).often,fun h => sufficient hm hp (test_of_often hm h)⟩

/-- At a cutoff of one any positive count forces the element one,
    incompatible with positive density along an unbounded sequence. -/
theorem cutoff_ge_two {X : ℕ → ℕ} (hm : StrictMono X) (h : DenseAt X) :
    ∀ i, 2 ≤ X i := by
  obtain ⟨A,hA,c,hc,hq⟩ := h
  intro i
  by_contra! hsmall
  have hpos : 0 < (trunc A (X i)).card := by
    exact_mod_cast (mul_nonneg hc.le (Nat.cast_nonneg _)).trans_lt (hq i)
  obtain ⟨a,ha⟩ := card_pos.mp hpos
  obtain ⟨⟨hlo,hhi⟩,ha⟩ := mem_trunc.mp ha
  have he : a = 1 := by omega
  subst a
  obtain ⟨j,hj⟩ := exists_nat_gt (1/c)
  have hx : 1 < c * X j := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (hj.trans_le (Nat.cast_le.mpr (hm.id_le j)))
  have hs : trunc A (X j) ⊆ {1} := by
    intro n hn
    exact mem_singleton.mpr (hA.2 1 ha n (mem_trunc.mp hn).2 (one_dvd n)).symm
  have hle : (trunc A (X j)).card ≤ 1 := by simpa using card_le_card hs
  exact (hx.trans (hq j)).not_ge (by exact_mod_cast hle)

theorem strict_criterion {X : ℕ → ℕ} (hm : StrictMono X) :
    DenseAt X ↔ (∀ i, 2 ≤ X i) ∧ Uniform (score X) := by
  constructor
  · exact fun h => ⟨cutoff_ge_two hm h,uniform_score (necessary h)⟩
  · exact fun h => (score_criterion hm.monotone h.1).mpr h.2

/-- Classification including the boundary case of a zero exponent. -/
theorem dyadic_all (n : ℕ → ℕ) (hn : StrictMono n) :
    DenseAt (dyadic n) ↔ (∀ i, 0 < n i) ∧ Uniform (score (dyadic n)) := by
  have hm : StrictMono (dyadic n) :=
    fun _ _ h => Nat.pow_lt_pow_right (by decide) (hn h)
  rw [strict_criterion hm]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    by_contra! he
    have hz : n i = 0 := by omega
    have hh := h i
    simp [dyadic, hz] at hh
  · intro h i
    simpa [dyadic] using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ n i from h i)

theorem score_antitone {X : ℕ → ℕ} (hm : Monotone X) : Antitone (score X) := by
  intro l k hlk
  unfold score level
  apply csSup_le
  · exact ⟨0,Or.inl rfl⟩
  intro t ht
  rcases ht with rfl | ⟨ht,hu,f,z,hf,hq⟩
  · exact (level_bounded _).1
  exact le_level ht hu ⟨f,z,⟨fun n hn => hf.1 n (Icc_subset_Icc_right (hm hlk) hn),
    fun a b ha hl hb => hf.2 a b ha hl (hb.trans (hm hlk))⟩,
    fun i hi => hq i (hi.trans hlk)⟩

theorem strict_often {X : ℕ → ℕ} (hm : StrictMono X) :
    DenseAt X ↔ (∀ i, 2 ≤ X i) ∧ Often (score X) :=
  ⟨fun h => ⟨cutoff_ge_two hm h,(uniform_score (necessary h)).often⟩,
    fun h => (often_criterion hm.monotone h.1).mpr h.2⟩

theorem dyadic_all_often (n : ℕ → ℕ) (hn : StrictMono n) :
    DenseAt (dyadic n) ↔ (∀ i, 0 < n i) ∧ Often (score (dyadic n)) := by
  rw [dyadic_all n hn]
  exact and_congr Iff.rfl ⟨Uniform.often,
    fun h => uniform_score (test_of_often (dyadic_mono hn.monotone) h)⟩

end PrimitiveGrowth.PeakLP
