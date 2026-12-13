module

public import Erdos892.HeadSupply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime incidence and reciprocal sums without asymptotic estimates
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def primesOver (s : Finset ℕ) := s.biUnion band

theorem mem_primesOver {p : ℕ} {s : Finset ℕ} :
    p ∈ primesOver s ↔ p.Prime ∧ height p ∈ s := by
  simp only [primesOver,mem_biUnion,mem_band]
  exact ⟨fun ⟨j,hj,hp,h⟩ => ⟨hp,h.symm ▸ hj⟩,
    fun ⟨hp,hj⟩ => ⟨_,hj,hp,rfl⟩⟩

theorem over_sum (s : Finset ℕ) :
    ∑ p ∈ primesOver s, 1/(p:ℝ) = ∑ j ∈ s, ∑ p ∈ band j, 1/(p:ℝ) := by
  apply sum_biUnion
  apply pairwiseDisjoint_iff.mpr
  rintro i _ j _ ⟨p,hp⟩
  obtain ⟨hi,hj⟩ := mem_inter.mp hp
  exact (mem_band.mp hi).2.symm.trans (mem_band.mp hj).2

theorem harmonic_block (v : ℕ) :
    ∑ j ∈ Icc 1 v, 1/(j:ℝ) ≤ 16*((height v:ℝ)+1) := by
  have hm : ∀ j ∈ Icc 1 v, height j ∈ range (height v + 1) := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (height_mono (mem_Icc.mp h).2))
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ _h ∈ range (height v+1), (16:ℝ)) ?_ ?_
  · refine sum_le_sum fun h _ => ?_
    let s := (Icc 1 v).filter fun j => height j = h
    have hs : s ⊆ range (16^(h+1)) := by
      intro j hj
      rw [mem_range,← (mem_filter.mp hj).2]
      exact hi j
    have hc : (s.card:ℝ) ≤ 16^(h+1) := by
      exact_mod_cast (card_le_card hs).trans_eq (card_range _)
    refine le_trans (b := ∑ _i ∈ s, 1/(16:ℝ)^h) ?_ ?_
    · refine sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) ?_
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      rw [← he]
      exact_mod_cast lo ((mem_Icc.mp hj).1 : 0 < j)
    · rw [sum_const,nsmul_eq_mul]
      rw [pow_succ'] at hc
      field_simp
      linarith
  · rw [sum_const,nsmul_eq_mul,card_range]
    push_cast
    exact le_of_eq (by ring)

theorem full_reciprocal (v : ℕ) :
    ∑ p ∈ primesOver (Icc 0 v), 1/(p:ℝ) ≤ 16+256*((height v:ℝ)+1) := by
  have he : Icc 0 v = insert 0 (Icc 1 v) := by ext j;simp;omega
  have h0 : ∑ p ∈ band 0, 1/(p:ℝ) ≤ 16 := by
    have hh : (band 0).card ≤ 16 :=
      (card_le_card (filter_subset Nat.Prime (Ico 1 16))).trans (by decide)
    refine (sum_le_card_nsmul _ _ 1 fun p hp => ?_).trans ?_
    · have h := (mem_band.mp hp).1
      exact (div_le_one (by exact_mod_cast h.pos : (0:ℝ) < p)).mpr (by exact_mod_cast h.one_le)
    · rw [nsmul_eq_mul,mul_one]
      exact_mod_cast hh
  rw [over_sum,he,sum_insert (by simp)]
  refine add_le_add h0 ?_
  refine le_trans (b := ∑ j ∈ Icc 1 v, (16:ℝ)*(1/(j:ℝ))) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    rw [← mul_div_assoc,mul_one]
    exact band_reciprocal (mem_Icc.mp hj).1
  · rw [← mul_sum]
    linarith [harmonic_block v]

theorem Window.top_reciprocal (w : Window) :
    ∑ p ∈ primesOver (Icc w.B w.v), 1/(p:ℝ) ≤ 1/32 := by
  have hb : (0:ℝ) < w.B := by exact_mod_cast w.B_pos
  have hc : (Icc w.B w.v).card * (32*16) ≤ w.B := by
    rw [Nat.card_Icc]
    have := w.short
    have := w.many
    have := width_pos w.k
    omega
  rw [over_sum]
  refine (sum_le_card_nsmul _ _ (16/(w.B:ℝ)) (fun j hj => ?_)).trans ?_
  · have hle := (mem_Icc.mp hj).1
    exact (band_reciprocal (w.B_pos.trans_le hle)).trans
      (div_le_div_of_nonneg_left (by norm_num) hb (by exact_mod_cast hle))
  · rw [nsmul_eq_mul]
    have h : ((Icc w.B w.v).card:ℝ) * (32*16) ≤ w.B := by exact_mod_cast hc
    field_simp
    linarith

theorem incidence {Y : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 Y) (P : Finset ℕ) :
    ∑ n ∈ s, ((P.filter fun p => p ∣ n).card:ℝ) ≤
      Y * ∑ p ∈ P, 1/(p:ℝ) := by
  simp_rw [← sum_boole (R := ℝ)]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [sum_boole]
  have hh : (s.filter fun n => p ∣ n) ⊆
      (range Y.succ).filter fun n => n ≠ 0 ∧ p ∣ n := by
    intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hp,hu⟩ := mem_Icc.mp (hs hn)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),by omega,hd⟩
  have hc := (card_le_card hh).trans_eq (Nat.card_multiples' Y p)
  refine ((Nat.cast_le (α := ℝ)).mpr hc).trans (Nat.cast_div_le.trans ?_)
  rw [← mul_div_assoc,mul_one]

end PrimitiveGrowth.Blocks

end
