module

public import Erdos892.Incidence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many squarefree smooth labels with few prime factors

Three exclusions suffice. Small square divisors are bounded by a
telescoping estimate. Large primes and the number of distinct primes
are controlled by incidences over the same interval.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def Smooth (B n : ℕ) : Prop := ∀ p ∈ n.primeFactors, height p < B
def limit (k : ℕ) : ℕ := 16^5 * (k+1)

def repeated (Y : ℕ) :=
  ((range Y.succ).filter fun n => n ≠ 0 ∧ 4 ∣ n) ∪ PeakLP.squares 2 Y

theorem repeated_bound (Y : ℕ) : ((repeated Y).card:ℝ) ≤ 3*(Y:ℝ)/4 := by
  refine ((Nat.cast_le (α := ℝ)).mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add,Nat.card_multiples']
  have h := PeakLP.squares_bound (by decide : 0 < 2) Y
  have h' := (Nat.cast_div_le (α := ℝ) (m := Y) (n := 4))
  norm_num at h h'
  linarith

theorem of_not_repeated {n Y : ℕ} (hn : n ∈ Icc 1 Y) (hr : n ∉ repeated Y) :
    Squarefree n := by
  intro d hd
  rw [Nat.isUnit_iff]
  have hp : 0 < n := (mem_Icc.mp hn).1
  by_cases hd0 : d = 0
  · subst d
    simp at hd
    omega
  by_cases hd1 : d = 1
  · exact hd1
  by_cases hd2 : d = 2
  · subst d
    exact (hr (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (mem_Icc.mp hn).2),hp.ne',hd⟩)))).elim
  · have hs : d^2 ∣ n := by rw [pow_two]; exact hd
    exact (hr (mem_union.mpr (.inr (PeakLP.squares_of_dvd hn (by omega : 2 < d) hs)))).elim

namespace Window

noncomputable def rough (w : Window) : Finset ℕ := by
  classical
  exact (Icc 1 w.Y).filter fun n => ¬ Smooth w.B n

def crowded (w : Window) := (Icc 1 w.Y).filter fun n => limit w.k < n.primeFactors.card

noncomputable def stock (w : Window) : Finset ℕ := by
  classical
  exact (Ioc (w.Y/16) w.Y).filter fun n =>
    Squarefree n ∧ Smooth w.B n ∧ n.primeFactors.card ≤ limit w.k

variable (w : Window)

theorem rank_positive : 0 < limit w.k := by unfold limit;positivity

theorem height_lt {n p : ℕ} (hn : n ∈ Icc 1 w.Y) (hp : p ∈ n.primeFactors) :
    height p ≤ w.v := by
  obtain ⟨hpos,hu⟩ := mem_Icc.mp hn
  have he : p ≤ w.Y := (Nat.le_of_dvd hpos (Nat.mem_primeFactors.mp hp).2.1).trans hu
  exact (height_bound he).trans (Nat.sub_le _ _)

theorem rough_bound : (w.rough.card:ℝ) ≤ (w.Y:ℝ)/32 := by
  classical
  let P := primesOver (Icc w.B w.v)
  have he : w.rough ⊆ Icc 1 w.Y := filter_subset _ _
  have h : (w.rough.card:ℝ) ≤ ∑ n ∈ w.rough, ((P.filter fun p => p ∣ n).card:ℝ) := by
    rw [show (w.rough.card:ℝ) = ∑ _n ∈ w.rough, (1:ℝ) by simp]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn,hr⟩ := mem_filter.mp hn
    unfold Smooth at hr
    push Not at hr
    obtain ⟨p,hp,hb⟩ := hr
    have hP : p ∈ P := mem_primesOver.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      mem_Icc.mpr ⟨hb,w.height_lt hn hp⟩⟩
    have hh : 1 ≤ (P.filter fun p => p ∣ n).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hP,(Nat.mem_primeFactors.mp hp).2.1⟩⟩
    exact_mod_cast hh
  refine (h.trans (incidence he P)).trans ?_
  exact (mul_le_mul_of_nonneg_left w.top_reciprocal (Nat.cast_nonneg (α := ℝ) w.Y)).trans_eq
    (by ring)

theorem rank_reciprocal :
    ∑ p ∈ primesOver (Icc 0 w.v), 1/(p:ℝ) ≤ (limit w.k:ℝ)/32 := by
  refine (full_reciprocal w.v).trans ?_
  have hv : (height w.v:ℝ) ≤ 8*((w.k:ℝ)+1)+1 := by exact_mod_cast w.v_high
  unfold limit
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) w.k]

theorem crowded_bound : (w.crowded.card:ℝ) ≤ (w.Y:ℝ)/32 := by
  let P := primesOver (Icc 0 w.v)
  have he : w.crowded ⊆ Icc 1 w.Y := filter_subset _ _
  have h : (w.crowded.card:ℝ) * limit w.k ≤
      ∑ n ∈ w.crowded, ((P.filter fun p => p ∣ n).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun n hn => Nat.cast_le.mpr ?_
    have hs : n.primeFactors ⊆ P.filter fun p => p ∣ n := by
      intro p hp
      refine mem_filter.mpr ⟨mem_primesOver.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        mem_Icc.mpr ⟨Nat.zero_le _,w.height_lt (he hn) hp⟩⟩,(Nat.mem_primeFactors.mp hp).2.1⟩
    exact (mem_filter.mp hn).2.le.trans (card_le_card hs)
  apply le_of_mul_le_mul_right _ (by exact_mod_cast w.rank_positive : (0:ℝ) < limit w.k)
  refine (h.trans (incidence he P)).trans ?_
  exact (mul_le_mul_of_nonneg_left w.rank_reciprocal (Nat.cast_nonneg (α := ℝ) w.Y)).trans_eq
    (by ring)

theorem mem_stock {n : ℕ} :
    n ∈ w.stock ↔ (w.Y/16 < n ∧ n ≤ w.Y) ∧ Squarefree n ∧ Smooth w.B n ∧
      n.primeFactors.card ≤ limit w.k := by
  classical
  rw [stock,mem_filter,mem_Ioc]

theorem stock_count : w.Y ≤ 8 * w.stock.card := by
  classical
  have hs : Ioc (w.Y/16) w.Y ⊆ w.stock ∪ (repeated w.Y ∪ (w.rough ∪ w.crowded)) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have h' : n ∈ Icc 1 w.Y := mem_Icc.mpr ⟨by omega,hu⟩
    by_cases hr : n ∈ repeated w.Y
    · exact mem_union_right _ (mem_union_left _ hr)
    by_cases hh : Smooth w.B n
    · by_cases hc : n.primeFactors.card ≤ limit w.k
      · exact mem_union_left _ ((w.mem_stock).mpr ⟨⟨hl,hu⟩,of_not_repeated h' hr,hh,hc⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨h',lt_of_not_ge hc⟩)))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h',hh⟩)))
  have hsum := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  rw [Nat.card_Ioc] at hsum
  have hr : w.Y ≤ w.Y/16 + (w.stock.card +
      ((repeated w.Y).card + (w.rough.card + w.crowded.card))) := by omega
  have hc := (Nat.cast_le (α := ℝ)).mpr hr
  push_cast at hc
  have hd := Nat.cast_div_le (m := w.Y) (n := 16) (α := ℝ)
  norm_num at hd
  have he : (w.Y:ℝ) ≤ 8 * w.stock.card := by
    linarith [repeated_bound w.Y,w.rough_bound,w.crowded_bound]
  exact_mod_cast he

theorem stock_enough : w.heads.card + (rows w.B).card ≤ w.stock.card := by
  have := w.heads_small
  have := w.rows_small
  have := w.stock_count
  omega

end Window

end PrimitiveGrowth.Blocks

end
