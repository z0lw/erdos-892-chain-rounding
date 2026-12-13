module

public import Erdos892.PrimeFlow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Running minima and summation by parts for prefix quotas
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

noncomputable def low (H : ℕ → ℝ) (n : ℕ) : ℝ :=
  (insert 1 (Icc 1 n)).inf' (insert_nonempty _ _) H

variable {a b n j l N : ℕ} {H : ℕ → ℝ} {r : ℝ}

theorem low_le (H : ℕ → ℝ) (ha : 0 < a) (hu : a ≤ n) : low H n ≤ H a :=
  inf'_le H (mem_insert_of_mem (mem_Icc.mpr ⟨ha,hu⟩))

theorem le_low (hn : 0 < n) (h : ∀ a ∈ Icc 1 n, r ≤ H a) : r ≤ low H n := by
  refine le_inf' _ _ (fun a ha => ?_)
  rcases mem_insert.mp ha with rfl | h'
  · exact h _ (mem_Icc.mpr ⟨le_rfl,hn⟩)
  · exact h a h'

theorem low_anti (H : ℕ → ℝ) : Antitone (low H) := by
  intro a b hab
  refine le_inf' _ _ (fun u hu => inf'_le H ?_)
  rcases mem_insert.mp hu with rfl|h
  · exact mem_insert_self _ _
  · obtain ⟨ha,hb⟩ := mem_Icc.mp h
    exact mem_insert_of_mem (mem_Icc.mpr ⟨ha,hb.trans hab⟩)

theorem low_nonneg (h : ∀ n, 0 ≤ H n) (n : ℕ) : 0 ≤ low H n :=
  le_inf' _ _ fun a _ => h a

/-- The quota at position i is the sum of the first i+1 increments. -/
noncomputable def quota (w : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range (i+1), w j

/-- Cost at u of the price placed on each of the demand inequalities. -/
noncomputable def bill (X : ℕ → ℕ) (l : ℕ) (y : ℕ → ℝ) (u : ℕ) :=
  ∑ i ∈ range (l+1) with u ≤ X i, y i

noncomputable def amount (w : ℕ → ℝ) (l : ℕ) (y : ℕ → ℝ) :=
  ∑ i ∈ range (l+1), y i * quota w i

noncomputable def score (X : ℕ → ℕ) (w H : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ range (l+1), w i * low H (X i)

theorem amount_eq (w y : ℕ → ℝ) (l : ℕ) :
    amount w l y =
      ∑ j ∈ range (l+1), w j * ∑ i ∈ Ico j (l+1), y i := by
  have h (i : ℕ) (hi : i ∈ range (l+1)) :
      quota w i = ∑ j ∈ range (l+1) with j ≤ i, w j := by
    have he : (range (l+1)).filter (fun j => j ≤ i) = range (i+1) := by
      ext j
      simp only [mem_filter,mem_range] at *
      omega
    rw [he]
    rfl
  unfold amount
  calc
    _ = ∑ i ∈ range (l+1), ∑ j ∈ range (l+1), if j ≤ i then w j * y i else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [h i hi,mul_comm,sum_mul,sum_filter]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        have he : Ico j (l+1) = (range (l+1)).filter (fun i => j ≤ i) := by
          ext i
          simp only [mem_filter,mem_range,mem_Ico,and_comm]
        rw [he,mul_sum,sum_filter]

theorem bill_eq (X : ℕ → ℕ) (f y : ℕ → ℝ) (l : ℕ)
    (hn : ∀ i ≤ l, X i ≤ N) :
    ∑ u ∈ Icc 1 N, bill X l y u * f u =
      ∑ i ∈ range (l+1), y i * ∑ u ∈ Icc 1 (X i), f u := by
  unfold bill
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have he : Icc 1 (X i) = (Icc 1 N).filter (fun u => u ≤ X i) := by
    ext u
    rw [mem_filter,mem_Icc,mem_Icc]
    have h := hn i (Nat.le_of_lt_succ (mem_range.mp hi))
    omega
  rw [he,mul_sum,sum_filter]

theorem bill_le_score {X : ℕ → ℕ} {w y : ℕ → ℝ}
    (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i ≤ l, 0 ≤ y i)
    (h : ∀ u ∈ Icc 1 (X l), bill X l y u ≤ H u) :
    amount w l y ≤ score X w H l := by
  rw [amount_eq]
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j)
  have hjl := Nat.le_of_lt_succ (mem_range.mp hj)
  refine le_low (hp j) fun u hu => ?_
  obtain ⟨ha,hb⟩ := mem_Icc.mp hu
  refine le_trans ?_ (h u (mem_Icc.mpr ⟨ha,hb.trans (hm hjl)⟩))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ =>
    hy i (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)))
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr h2,hb.trans (hm h1)⟩

/-- Prefix increments paired with the drops in a nonnegative decreasing
sequence. The last drop goes all the way to zero. -/
noncomputable def stop (m : ℕ → ℝ) (l i : ℕ) : ℝ := if i ≤ l then m i else 0
noncomputable def diff (m : ℕ → ℝ) (l i : ℕ) : ℝ := stop m l i - stop m l (i+1)

theorem diff_nonneg {m : ℕ → ℝ} (hn : ∀ i, 0 ≤ m i) (hm : Antitone m) (i l : ℕ) :
    0 ≤ diff m l i := by
  unfold diff stop
  split_ifs with h h'
  · exact sub_nonneg.mpr (hm (Nat.le_succ _))
  · simpa using hn i
  · omega
  · simp

theorem tail_eq (m : ℕ → ℝ) (hj : j ≤ l) :
    ∑ i ∈ Ico j (l+1), diff m l i = m j := by
  have h := sum_Ico_sub (stop m l) (show j ≤ l+1 by omega)
  unfold diff
  rw [sum_sub_distrib] at h ⊢
  rw [show stop m l (l+1) = 0 by simp [stop], show stop m l j = m j by simp [stop,hj]] at h
  linarith

theorem bill_drops {X : ℕ → ℕ} (hm : Monotone X)
    (hn : ∀ n, 0 ≤ H n) (l : ℕ) (hu : 0 < n) :
    bill X l (diff (fun i => low H (X i)) l) n ≤ H n := by
  let m := fun i => low H (X i)
  have hm' : Antitone m := (low_anti H).comp_monotone hm
  let S := (range (l+1)).filter (fun i => n ≤ X i)
  change ∑ i ∈ S, diff m l i ≤ H n
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    exact hn n
  let k := S.min' he
  have hk : k ∈ S := min'_mem S he
  obtain ⟨hr,hx⟩ := mem_filter.mp hk
  have hsub : S ⊆ Ico k (l+1) := fun i hi =>
    mem_Ico.mpr ⟨min'_le _ _ hi,mem_range.mp (mem_filter.mp hi).1⟩
  calc
    _ ≤ ∑ i ∈ Ico k (l+1), diff m l i := sum_le_sum_of_subset_of_nonneg hsub
        fun i _ _ => diff_nonneg (fun j => low_nonneg hn (X j)) hm' i l
    _ = m k := tail_eq m (Nat.le_of_lt_succ (mem_range.mp hr))
    _ ≤ _ := low_le H hu hx

theorem Law.weak {R t : ℝ} {e : EdgeMass} {X : ℕ → ℕ} {w f z : ℕ → ℝ}
    (h : Law R e) (hm : Monotone X) (hp : ∀ i, 0 < X i)
    (hf : PeakLP.Feasible (X l) f z)
    (hq : ∀ i ≤ l, t * quota w i ≤ ∑ u ∈ Icc 1 (X i), f u) :
    t * score X w (income R e) l ≤ R := by
  let m := fun i => low (income R e) (X i)
  let y := diff m l
  have hy : ∀ i, 0 ≤ y i := fun i => diff_nonneg
    (fun j => low_nonneg h.nonneg (X j)) ((low_anti _).comp_monotone hm) i l
  have ha : amount w l y = score X w (income R e) l := by
    rw [amount_eq]
    exact sum_congr rfl fun i hi => congrArg (w i * ·)
      (tail_eq m (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [← ha]
  unfold amount
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range (l+1), y i * ∑ u ∈ Icc 1 (X i), f u := by
        refine sum_le_sum fun i hi => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hq _ (Nat.le_of_lt_succ (mem_range.mp hi))) (hy i)
    _ = _ := (bill_eq X f y l (N := X l) (fun _ hi => hm hi)).symm
    _ ≤ ∑ n ∈ Icc 1 (X l), income R e n * f n := by
        refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (hf.1 n hn).1
        exact bill_drops hm h.nonneg l (mem_Icc.mp hn).1
    _ ≤ R := h.mass hf (hp l)

end PrimitiveGrowth.Flow

end
