module

public import Erdos892.PeakFactors
public import Erdos892.Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring the linear mass to squarefree cofactors

The same multiplier average is used for every cutoff. At a fixed cutoff
each cofactor gets as coefficient the number of its eligible multipliers.
This avoids choosing a preferred scale separately at each cutoff.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.PeakLP

/-- Potentials certify that a chain has total f-mass at most one. Only
    positive arguments matter. -/
structure Plan (f z : ℕ → ℝ) : Prop where
  box : ∀ n : ℕ, 0 < n → 0 ≤ f n ∧ f n ≤ z n ∧ z n ≤ 1
  step : ∀ a b : ℕ, 0 < a → a < b → a ∣ b → z a + f b ≤ z b

theorem Plan.nonneg {f z : ℕ → ℝ} (hf : Plan f z) {n : ℕ} (hn : 0 < n) : 0 ≤ f n :=
  (hf.box n hn).1

theorem Plan.le_one {f z : ℕ → ℝ} (hf : Plan f z) {n : ℕ} (hn : 0 < n) : f n ≤ 1 :=
  (hf.box n hn).2.1.trans (hf.box n hn).2.2

noncomputable def avg (f : ℕ → ℝ) (R m : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R, f (d*m) / d

theorem Plan.avg_box {f z : ℕ → ℝ} (hf : Plan f z) (R : ℕ)
    {m : ℕ} (hm : 0 < m) :
    0 ≤ avg f R m ∧ avg f R m ≤ avg z R m ∧ avg z R m ≤ H R := by
  have h (d : ℕ) (hd : d ∈ Icc 1 R) := hf.box (d*m) (Nat.mul_pos (mem_Icc.mp hd).1 hm)
  exact ⟨sum_nonneg fun d hd => div_nonneg (h d hd).1 (Nat.cast_nonneg _),
    sum_le_sum fun d hd => div_le_div_of_nonneg_right (h d hd).2.1 (Nat.cast_nonneg _),
    sum_le_sum fun d hd => div_le_div_of_nonneg_right (h d hd).2.2 (Nat.cast_nonneg _)⟩

theorem Plan.avg_step {f z : ℕ → ℝ} (hf : Plan f z) (R : ℕ)
    {m n : ℕ} (hm : 0 < m) (hlt : m < n) (hdv : m ∣ n) :
    avg z R m + avg f R n ≤ avg z R n := by
  unfold avg
  rw [← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp : 0 < d := (mem_Icc.mp hd).1
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (hf.step _ _ (Nat.mul_pos hp hm) (Nat.mul_lt_mul_of_pos_left hlt hp)
      (Nat.mul_dvd_mul_left d hdv)) (Nat.cast_nonneg _)

def slots (R X m : ℕ) := ((Icc 1 R).filter fun d => d*m ≤ X).card

theorem slots_le (R X m : ℕ) : slots R X m ≤ R := by
  simpa only [slots, Nat.card_Icc, Nat.add_sub_cancel] using
    (card_filter_le (Icc 1 R) (fun d => d*m ≤ X))

theorem le_slots {d R X m : ℕ} (hd : d ≤ R) (hx : d*m ≤ X) :
    d ≤ slots R X m := by
  have sub : Icc 1 d ⊆ (Icc 1 R).filter fun k => k*m ≤ X := by
    intro k hk
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hd hk,
      (Nat.mul_le_mul_right m (mem_Icc.mp hk).2).trans hx⟩
  simpa only [slots, Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub

theorem slots_sum {C : Finset ℕ} (hC : ∀ m ∈ C, 0 < m) (R X : ℕ) :
    ∑ m ∈ C, (slots R X m : ℝ) ≤ (X:ℝ) * H R := by
  have he (m : ℕ) : (slots R X m : ℝ) =
      ∑ d ∈ Icc 1 R, if d*m ≤ X then (1:ℝ) else 0 := by
    simp only [slots, sum_boole]
  simp_rw [he]
  rw [sum_comm, H, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp : 0 < d := (mem_Icc.mp hd).1
  have sub : C.filter (fun m => d*m ≤ X) ⊆ Icc 1 (X/d) := by
    intro m hm
    obtain ⟨hm,hx⟩ := mem_filter.mp hm
    rw [mul_comm] at hx
    exact mem_Icc.mpr ⟨hC m hm, (Nat.le_div_iff_mul_le hp).mpr hx⟩
  rw [sum_boole]
  have h := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [← mul_div_assoc, mul_one]
  exact (Nat.cast_le.mpr h).trans Nat.cast_div_le

/-- Only cofactors in this finite interval are needed to recover the mass
    of the integers retained by the sieve. -/
noncomputable def candidates (D X : ℕ) : Finset ℕ := trunc {m | usable m} (X/D)

theorem mem_candidates {m D X : ℕ} (hD : 0 < D) :
    m ∈ candidates D X ↔ usable m ∧ D*m ≤ X := by
  rw [candidates, mem_trunc, Nat.le_div_iff_mul_le hD, mul_comm m]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun ⟨h,hx⟩ => ⟨⟨h.1,hx⟩,h⟩⟩

theorem Plan.recover {f z : ℕ → ℝ} (hf : Plan f z) {D : ℕ} (hD : 0 < D) (B X : ℕ) :
    ∑ n ∈ kept D B X, f n ≤
      ∑ m ∈ candidates D X, avg f (top D B) m * slots (top D B) X m := by
  classical
  let R := top D B
  have hex (n : ℕ) : ∃ p : ℕ × ℕ, n ∈ kept D B X →
      p ∈ candidates D X ×ˢ Icc 1 R ∧ p.2*p.1=n := by
    by_cases hn : n ∈ kept D B X
    · obtain ⟨d,hd,m,hm,he⟩ := kept_factors hn
      have hxn : d*m ≤ X := he.le.trans (mem_Icc.mp (mem_sdiff.mp hn).1).2
      obtain ⟨hld,hud⟩ := mem_Icc.mp hd
      exact ⟨(m,d), fun _ => ⟨mem_product.mpr ⟨(mem_candidates hD).mpr
        ⟨hm,(Nat.mul_le_mul_right m hld).trans hxn⟩,
        mem_Icc.mpr ⟨hD.trans_le hld,hud⟩⟩,he⟩⟩
    · exact ⟨(1,1),fun h => (hn h).elim⟩
  choose φ hφ using hex
  have hj : Set.InjOn φ (kept D B X : Set ℕ) := by
    intro a ha b hb he
    rw [← (hφ a ha).2, he, (hφ b hb).2]
  have hs : (kept D B X).image φ ⊆ candidates D X ×ˢ Icc 1 R := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    exact (hφ n hn).1
  let w (p : ℕ × ℕ) : ℝ := f (p.2*p.1) / p.2 * slots R X p.1
  have h := sum_le_sum_of_injOn (f := f) (g := w) φ hj hs (by
    intro n hn
    obtain ⟨hm,hd⟩ := mem_product.mp (hφ n hn).1
    obtain ⟨hp,hu⟩ := mem_Icc.mp hd
    have hn' := mem_Icc.mp (mem_sdiff.mp hn).1
    have hx := le_slots hu ((hφ n hn).2.le.trans hn'.2)
    have hdp : (0:ℝ) < (φ n).2 := by exact_mod_cast hp
    unfold w
    rw [(hφ n hn).2]
    calc
      _ = f n / (φ n).2 * (φ n).2 := (div_mul_cancel₀ _ hdp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hx)
        (div_nonneg (hf.nonneg hn'.1) hdp.le)) (by
    intro p hp _
    obtain ⟨hm,hd⟩ := mem_product.mp hp
    have hm' := ((mem_candidates hD).mp hm).1.1
    exact mul_nonneg (div_nonneg (hf.nonneg (Nat.mul_pos (mem_Icc.mp hd).1 hm'))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  simpa only [sum_product, w, avg, sum_mul, R] using h

/-- The fixed threshold set, independent of the cutoff. -/
def high (f : ℕ → ℝ) (R : ℕ) (η : ℝ) : Set ℕ :=
  {m | usable m ∧ η ≤ avg f R m}

theorem Plan.threshold {f z : ℕ → ℝ} (hf : Plan f z) {D : ℕ}
    (hD : 0 < D) (R X : ℕ) {η : ℝ} (hp : 0 ≤ η) :
    ∑ m ∈ candidates D X, avg f R m * slots R X m ≤
      η * ((X:ℝ) * H R) + H R * R * (trunc (high f R η) (X/D)).card := by
  classical
  have hm : ∀ m ∈ candidates D X, 0 < m :=
    fun _ h => ((mem_candidates hD).mp h).1.1
  have he : (candidates D X).filter (fun m => η ≤ avg f R m) =
      trunc (high f R η) (X/D) := by
    ext m
    simp only [mem_filter,candidates,mem_trunc,high,Set.mem_ofPred_eq,and_assoc]
  calc
    _ ≤ ∑ m ∈ candidates D X, (η * slots R X m +
          if η ≤ avg f R m then H R * R else 0) := by
      refine sum_le_sum fun m h => ?_
      have hs : (0:ℝ) ≤ slots R X m := Nat.cast_nonneg _
      split
      · have hfu := (hf.avg_box R (hm m h)).2
        exact (mul_le_mul (hfu.1.trans hfu.2) (by exact_mod_cast slots_le R X m)
          hs (H_nonneg R)).trans (le_add_of_nonneg_left (mul_nonneg hp hs))
      · rename_i hη
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hη) hs
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, he, sum_const, nsmul_eq_mul,
        mul_comm ((trunc (high f R η) (X/D)).card : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left (slots_sum hm R X) hp) le_rfl

theorem Plan.high_mass {f z : ℕ → ℝ} (hf : Plan f z) {D B X : ℕ}
    {δ η : ℝ} (hD : 1 < D) (hr : rate B * H D ≤ δ/8) (hd : 1/(D:ℝ) ≤ δ/8)
    (hx : (D:ℝ) * B.factorial ≤ δ/4 * X)
    (hp : 0 ≤ η) (het : η * H (top D B) ≤ δ/4)
    (hs : δ * X ≤ ∑ n ∈ Icc 1 X, f n) :
    δ/4 * X ≤ H (top D B) * top D B *
      (trunc (high f (top D B) η) (X/D)).card := by
  have h0 := Nat.zero_lt_of_lt hD
  have h := kept_mass hD hr hd hx (fun _ h => hf.le_one (mem_Icc.mp h).1) hs
  have h' := (h.trans (hf.recover h0 B X)).trans (hf.threshold h0 _ _ hp)
  linarith [mul_le_mul_of_nonneg_right het (Nat.cast_nonneg (α := ℝ) X)]

end PrimitiveGrowth.PeakLP
