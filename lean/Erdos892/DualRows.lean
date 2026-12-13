module

public import Erdos892.ChainDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the individual inequalities from elementary prices
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Flow

namespace Dual

open scoped Classical

noncomputable def single (i n : ℕ) : ℝ := if n = i then 1 else 0

noncomputable def lower (i : ℕ) : Dual := ⟨single i,0,0,0,0⟩
noncomputable def upper (i : ℕ) : Dual := ⟨0,single i,0,0,0⟩
noncomputable def first : Dual := ⟨0,0,0,1,0⟩
noncomputable def step (a n : ℕ) : Dual :=
  ⟨0,0,fun u v => single a u * single n v,0,0⟩
noncomputable def demandRow (i : ℕ) : Dual := ⟨0,0,0,0,single i⟩

theorem single_pos (i n : ℕ) : 0 ≤ single i n := by
  unfold single
  split <;> norm_num

theorem lower_good (i : ℕ) : Good (lower i) := by simp [Good,lower,single_pos]
theorem upper_good (i : ℕ) : Good (upper i) := by simp [Good,upper,single_pos]
theorem demandRow_good (i : ℕ) : Good (demandRow i) := by simp [Good,demandRow,single_pos]
theorem first_good : Good first := by simp [Good,first]
theorem step_good (i j : ℕ) : Good (step i j) :=
  ⟨fun _ => le_rfl,fun _ => le_rfl,fun _ _ => mul_nonneg (single_pos _ _) (single_pos _ _),
    le_rfl,fun _ => le_rfl⟩

theorem single_sum {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : ∑ n ∈ s, single i n = 1 := by
  rw [sum_eq_single_of_mem i hi (fun n _ hn => by simp [single,hn])]
  simp [single]

theorem single_apply {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (f : ℕ → ℝ) :
    ∑ n ∈ s, single i n * f n = f i := by
  rw [sum_eq_single_of_mem i hi (fun n _ hn => by simp [single,hn])]
  simp [single]

theorem step_income {a n : ℕ} (ha : Arc a n) (m : ℕ) :
    income 0 (step a n).e m = single n m := by
  simp only [income,step,ite_self,zero_add,← sum_mul]
  by_cases hm : m = n
  · subst m
    rw [single_sum (mem_pred.mpr ha),one_mul]
  · simp [single,hm]

theorem step_out {a n N : ℕ} (ha : Arc a n) (hn : n ≤ N) (u : ℕ) :
    out (step a n).e u N = single a u := by
  simp only [out,step,← mul_sum]
  by_cases hu : u = a
  · subst u
    rw [single_sum (mem_succ.mpr ⟨ha,hn⟩),mul_one]
  · simp [single,hu]

theorem empty_income (u : ℕ) : income 0 0 u = 0 := by simp [income]
theorem empty_out (u N : ℕ) : out 0 u N = 0 := by simp [out]
theorem empty_bill (X : ℕ → ℕ) (l u : ℕ) : bill X l 0 u = 0 := by simp [bill]
theorem empty_amount (w : ℕ → ℝ) (l : ℕ) : amount w l 0 = 0 := by simp [amount]
theorem origin_income (u : ℕ) : income 1 0 u = single 1 u := by simp [income,single]

def Accept (X : ℕ → ℕ) (w : ℕ → ℝ) (l : ℕ) (t : ℝ) (x : Var → ℝ) (b : Dual) :=
  ∑ v ∈ vars (X l), coeff X l b v * x v ≤ cost X w l t b

variable {X : ℕ → ℕ} {w : ℕ → ℝ} {l i n a : ℕ} {t : ℝ} {x : Var → ℝ}

theorem read_lower (hi : i ∈ Icc 1 (X l)) (h : Accept X w l t x (lower i)) :
    0 ≤ x (.inl i) := by
  simp only [Accept,lower,vars,sum_disjSum,coeff,cost,empty_income,empty_bill,empty_amount,
    empty_out,Pi.zero_apply,zero_sub,sub_zero,zero_mul,mul_zero,neg_mul,
    sum_neg_distrib,sum_const_zero,single_apply hi (fun n => x (.inl n)),add_zero] at h
  linarith

theorem read_upper (hi : i ∈ Icc 1 (X l)) (h : Accept X w l t x (upper i)) :
    x (.inr i) ≤ 1 := by
  simpa only [Accept,upper,vars,sum_disjSum,coeff,cost,empty_income,empty_bill,empty_amount,
    empty_out,Pi.zero_apply,sub_zero,zero_add,zero_mul,mul_zero,
    sum_const_zero,single_sum hi,single_apply hi (fun n => x (.inr n)),add_zero] using h

theorem read_first (hp : 0 < X l) (h : Accept X w l t x first) :
    x (.inl 1) ≤ x (.inr 1) := by
  have hi : 1 ∈ Icc 1 (X l) := mem_Icc.mpr ⟨le_rfl,hp⟩
  simp only [Accept,first,vars,sum_disjSum,coeff,cost,origin_income,empty_bill,empty_amount,
    empty_out,Pi.zero_apply,sub_zero,zero_sub,zero_add,mul_zero,neg_mul,
    sum_neg_distrib,sum_const_zero,single_apply hi (fun n => x (.inl n)),
    single_apply hi (fun n => x (.inr n))] at h
  linarith

theorem read_step (ha : Arc a n) (hn : n ≤ X l) (h : Accept X w l t x (step a n)) :
    x (.inr a) + x (.inl n) ≤ x (.inr n) := by
  have hn' : n ∈ Icc 1 (X l) := mem_Icc.mpr ⟨ha.pos,hn⟩
  have ha' : a ∈ Icc 1 (X l) := mem_Icc.mpr ⟨ha.1,ha.lt.le.trans hn⟩
  simp only [Accept,vars,sum_disjSum,coeff,cost,
    show (step a n).R = 0 from rfl,show (step a n).u = 0 from rfl,
    show (step a n).d = 0 from rfl,show (step a n).y = 0 from rfl,
    step_income ha,step_out ha hn,empty_bill,empty_amount,Pi.zero_apply,
    sub_zero,zero_add,mul_zero,sub_mul,sum_sub_distrib,sum_const_zero,
    single_apply hn' (fun m => x (.inl m)), single_apply hn' (fun m => x (.inr m)),
    single_apply ha' (fun m => x (.inr m))] at h
  linarith

theorem read_demand (hm : Monotone X) (hi : i ≤ l)
    (h : Accept X w l t x (demandRow i)) :
    t * quota w i ≤ ∑ u ∈ Icc 1 (X i), x (.inl u) := by
  have hi' : i ∈ range (l+1) := mem_range.mpr (Nat.lt_succ_of_le hi)
  simp only [Accept,demandRow,vars,sum_disjSum,coeff,cost,empty_income,empty_out,
    Pi.zero_apply,sub_zero,zero_sub,zero_mul,neg_mul,sum_neg_distrib,
    sum_const_zero,add_zero] at h
  rw [bill_eq X (fun u => x (.inl u)) (single i) l (fun _ hu => hm hu),
    single_apply hi' (fun j => ∑ u ∈ Icc 1 (X j), x (.inl u)),
    amount,single_apply hi' (quota w)] at h
  linarith

/-- A finite list of prices tests every row of the primal system. -/
theorem rows (X : ℕ → ℕ) (w : ℕ → ℝ) (l : ℕ) (t : ℝ)
    (h : ∀ b : Dual, Good b → Balanced X l b → 0 ≤ cost X w l t b) :
    ∃ x : Var → ℝ, Accept X w l t x first ∧
      (∀ i ∈ Icc 1 (X l), Accept X w l t x (lower i) ∧ Accept X w l t x (upper i)) ∧
      (∀ a n, Arc a n → n ≤ X l → Accept X w l t x (step a n)) ∧
      (∀ i ≤ l, Accept X w l t x (demandRow i)) := by
  let U := Icc 1 (X l)
  let S := insert first ((U.image lower ∪ U.image upper) ∪
    ((U ×ˢ U).image (fun p => step p.1 p.2) ∪ (range (l+1)).image demandRow))
  obtain ⟨x,hx⟩ := Prices.feasible (prices X w l t) (vars (X l)) Good (S.filter Good)
    (good_cone X w l t) (fun _ hb => (mem_filter.mp hb).2) h
  have app (b : Dual) (hg : Good b) (hb : b ∈ S) : Accept X w l t x b :=
    hx b (mem_filter.mpr ⟨hb,hg⟩)
  refine ⟨x,app _ first_good (mem_insert_self ..),fun i hi => ⟨?_,?_⟩,?_,?_⟩
  · exact app _ (lower_good i) (mem_insert_of_mem (mem_union_left _
      (mem_union_left _ (mem_image_of_mem lower hi))))
  · exact app _ (upper_good i) (mem_insert_of_mem (mem_union_left _
      (mem_union_right _ (mem_image_of_mem upper hi))))
  · intro a n ha hn
    have hp : (a,n) ∈ U ×ˢ U := mem_product.mpr ⟨mem_Icc.mpr ⟨ha.1,ha.lt.le.trans hn⟩,
      mem_Icc.mpr ⟨ha.pos,hn⟩⟩
    exact app _ (step_good a n) (mem_insert_of_mem (mem_union_right _
      (mem_union_left _ (mem_image.mpr ⟨(a,n),hp,rfl⟩))))
  · intro i hi
    exact app _ (demandRow_good i) (mem_insert_of_mem (mem_union_right _
      (mem_union_right _ (mem_image_of_mem demandRow (mem_range.mpr (Nat.lt_succ_of_le hi))))))

theorem from_rows (hm : Monotone X) (hp : 0 < X l)
    (h : ∀ b : Dual, Good b → Balanced X l b → 0 ≤ cost X w l t b) :
    ∃ f z, PeakLP.Feasible (X l) f z ∧
      ∀ i ≤ l, t * quota w i ≤ ∑ n ∈ Icc 1 (X i), f n := by
  obtain ⟨x,h1,hb,hs,hq⟩ := rows X w l t h
  have hz (n : ℕ) (hn : n ∈ Icc 1 (X l)) : x (.inl n) ≤ x (.inr n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      rcases eq_or_lt_of_le hl with he|he
      · subst n
        exact read_first hp h1
      obtain ⟨a,ha⟩ := pred_exists he
      have har := mem_pred.mp ha
      have ha' := mem_Icc.mpr ⟨har.1, har.lt.le.trans hu⟩
      have hz' := (read_lower ha' (hb a ha').1).trans (ih a har.lt ha')
      exact (le_add_of_nonneg_left hz').trans (read_step har hu (hs a n har hu))
  refine ⟨fun n => x (.inl n),fun n => x (.inr n),GrowthLP.edges_iff.mp ⟨?_,?_⟩,
    fun i hi => read_demand hm hi (hq i hi)⟩
  · exact fun n hn => ⟨read_lower hn (hb n hn).1,hz n hn,read_upper hn (hb n hn).2⟩
  · intro a p ha hprime hu
    have har : Arc a (a*p) := ⟨ha,p,hprime,rfl⟩
    exact read_step har hu (hs _ _ har hu)

end Dual

/-- One ordinary fractional chain plan meeting all cumulative quotas. -/
def Realizes (X : ℕ → ℕ) (w : ℕ → ℝ) (l : ℕ) (t : ℝ) : Prop :=
  ∃ f z, PeakLP.Feasible (X l) f z ∧
    ∀ i ≤ l, t * quota w i ≤ ∑ n ∈ Icc 1 (X i), f n

/-- Exact finite duality, with no optimization theorem as a hypothesis. -/
theorem finite_iff {X : ℕ → ℕ} {w : ℕ → ℝ} {l : ℕ} {t : ℝ}
    (hm : Monotone X) (hp : ∀ i, 0 < X i) (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) :
    Realizes X w l t ↔ ∀ R e, Law R e → t * score X w (income R e) l ≤ R := by
  constructor
  · rintro ⟨_,_,hf,hq⟩ _ _ h
    exact h.weak hm hp hf hq
  · intro h
    refine Dual.from_rows hm (hp _) fun b hb hbal => ?_
    rw [Dual.cost,Dual.source hbal (hp _)]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (Dual.cover hm hp hw hb hbal) ht).trans
      (h _ _ (Dual.cut_law hb hbal)))

end PrimitiveGrowth.Flow

end
