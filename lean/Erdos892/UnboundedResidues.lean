module

public import Erdos892.CapCriterion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded alphabets with any strict first-row budget
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow.Caps

open Filter

def width (t : ℕ → ℕ) (i : ℕ) : ℕ := 1 + #((range i).filter fun j => t j ≤ i)

theorem width_mono (t : ℕ → ℕ) : Monotone (width t) := by
  intro a b hab
  refine Nat.add_le_add_left (card_le_card (fun j hj => ?_)) 1
  obtain ⟨ha,ht⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp ha).trans_le hab),ht.trans hab⟩

theorem width_large (t : ℕ → ℕ) (k : ℕ) : ∃ n, k ≤ width t n := by
  let n := max k ((range k).sup t)
  have h : range k ⊆ (range n).filter fun j => t j ≤ n := by
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hj).trans_le (le_max_left _ _)),
      (le_sup (f := t) hj).trans (le_max_right _ _)⟩
  refine ⟨n,?_⟩
  have he := card_le_card h
  rw [card_range] at he
  exact he.trans (Nat.le_add_left _ _)

variable {r : ℝ} {f : ℕ → ℝ}

theorem tail_cut (hf : HasSum f r) (hp : ∀ i, 0 ≤ f i) (ε : ℝ) (he : 0 < ε) :
    ∃ m, ∀ N, ∑ i ∈ range N, (if m ≤ i then f i else 0) ≤ ε := by
  obtain ⟨m,hm⟩ := (hf.tendsto_sum_nat.eventually
    (lt_mem_nhds (show r-ε < r by linarith))).exists
  change r-ε < ∑ i ∈ range m, f i at hm
  refine ⟨m,fun N => ?_⟩
  let s := (range N).filter (fun i => m ≤ i)
  have hd : Disjoint (range m) s :=
    disjoint_left.mpr fun _ hi hs => not_le.mpr (mem_range.mp hi) (mem_filter.mp hs).2
  have hh := (hf.summable.sum_le_tsum (range m ∪ s) (fun i _ => hp i)).trans_eq hf.tsum_eq
  rw [sum_union hd] at hh
  rw [← sum_filter]
  change ∑ i ∈ s, f i ≤ ε
  linarith

theorem width_sum (hf : HasSum f r) (hp : ∀ i, 0 ≤ f i) (hr : r < 1) :
    ∃ t : ℕ → ℕ, ∃ y : ℝ, y < 1 ∧ HasSum (fun i => (width t i:ℝ) * f i) y := by
  let a := (1-r)/4
  have ha : 0 < a := by unfold a; linarith
  have ht (j : ℕ) := tail_cut hf hp (a * (1/2:ℝ)^j) (by positivity)
  choose t tt using ht
  have hg : HasSum (fun j : ℕ => a * (1/2:ℝ)^j) (2*a) := by
    convert (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left a using 1
    ring
  have hle (N : ℕ) : ∑ i ∈ range N, (width t i:ℝ)*f i ≤ r + 2*a := by
    calc
      _ ≤ ∑ i ∈ range N, (f i + ∑ j ∈ range N, if t j ≤ i then f i else 0) := by
        refine sum_le_sum fun i hi => ?_
        have he : ((range i).filter fun j => t j ≤ i) ⊆
            ((range N).filter fun j => t j ≤ i) :=
          filter_subset_filter _ (range_mono (mem_range.mp hi).le)
        rw [← sum_filter,sum_const,nsmul_eq_mul,width,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he)) (hp i)) _
      _ ≤ _ := by
        rw [sum_add_distrib,sum_comm (s := range N) (t := range N)]
        refine add_le_add ((hf.summable.sum_le_tsum _ (fun i _ => hp i)).trans_eq hf.tsum_eq) ?_
        exact (sum_le_sum fun j _ => tt j N).trans
          ((hg.summable.sum_le_tsum _ (fun j _ => by positivity)).trans_eq hg.tsum_eq)
  have hn (i : ℕ) := mul_nonneg (Nat.cast_nonneg (α := ℝ) (width t i)) (hp i)
  exact ⟨t,_,(Real.tsum_le_of_sum_range_le hn hle).trans_lt
    (by unfold a; linarith),(summable_of_sum_range_le hn hle).hasSum⟩

/-- A strictly feasible cap always has room for a growing alphabet of residues. -/
theorem growing_budget {D : ℕ → ℕ} (hf : Fits D) :
    ∃ W : ℕ → ℕ, Schedule W ∧ (∀ k : ℕ, ∃ n, k ≤ W n) ∧ Budget D W := by
  obtain ⟨r,hr,hs⟩ := unit_budget.mpr hf
  obtain ⟨t,y,hy,ht⟩ := width_sum (root_sum_iff.mpr hs) (cost_nonneg _ _ _) hr
  let W (p : ℕ) := width t p.primeCounting'
  refine ⟨W,⟨fun _ _ => Nat.add_pos_left Nat.one_pos _,
    (width_mono t).comp Nat.monotone_primeCounting'⟩,?_,y,hy,root_sum_iff.mp ?_⟩
  · intro k
    obtain ⟨i,hi⟩ := width_large t k
    exact ⟨primeAt i,by simpa only [W,primeAt,Nat.primeCounting'_nth_eq] using hi⟩
  · exact ht.congr_fun fun i => by
      simp only [cost,W,primeAt,Nat.primeCounting'_nth_eq,unitWidth,Nat.cast_one,mul_one_div]

theorem growing_residues {D : ℕ → ℕ} (hd : Schedule D) (hf : Fits D) :
    ∃ W : ℕ → ℕ, Schedule W ∧ (∀ k : ℕ, ∃ n, k ≤ W n) ∧
      ∀ z, GrowthTest (Coded D W z) ∧ DensityTest (Coded D W z) := by
  obtain ⟨W,hw,hl,hb⟩ := growing_budget hf
  obtain ⟨hg,hp⟩ := residue_threshold hd hw
  exact ⟨W,hw,hl,fun z => ⟨hg.mpr hb z,hp.mpr hb z⟩⟩

end PrimitiveGrowth.Flow.Caps

end
