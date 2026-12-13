module

public import Erdos892.RoundLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discarding sparse types of factors without losing their mass

If the generating set has a sufficiently small counting bound, the
monoid it generates still satisfies a uniform budget. The argument
counts products of any length and does not require unique decomposition.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

variable {S T I G : Set ℕ} {C : ℝ}

theorem cap_upper (n : ℕ) : cap (n+1) ≤ 16 * cap n := by
  have h : kernel (n+1) ≤ kernel n := by
    unfold kernel
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  unfold cap
  rw [pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)

theorem loss_pow (n : ℕ) : loss (16^n) = cap n := by
  rw [loss,Nat.log_pow (by decide : 1 < 16)]

theorem one_le_loss (X : ℕ) : 1 ≤ 2 * loss X := by
  unfold loss
  linarith [cap_lb (Nat.log 16 X),Nat.cast_nonneg (α := ℝ) (Nat.log 16 X)]

theorem budget_finite (s : Finset ℕ) : ∃ C, Budget (↑s : Set ℕ) C := by
  refine ⟨2 * ((s.card:ℝ) + 1),by positivity,fun n => ?_⟩
  have hs : trunc (↑s : Set ℕ) (16^(n+1)) ⊆ s := fun _ h => (mem_trunc.mp h).2
  refine ((Nat.cast_le (α := ℝ)).mpr (card_le_card hs)).trans ?_
  have hh := cap_lb n
  have hx : (1:ℝ) ≤ 2 * cap n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [Nat.cast_nonneg (α := ℝ) s.card,cap_pos n]

theorem budget_squares : Budget {a : ℕ | ∃ b : ℕ, b^2 = a} 8 := by
  refine ⟨by norm_num,fun n => ?_⟩
  have hs : trunc {a : ℕ | ∃ b : ℕ, b^2 = a} (16^(n+1)) ⊆
      (Icc 1 (4^(n+1) : ℕ)).image (· ^ 2) := by
    intro a ha
    obtain ⟨⟨hp,hu⟩,b,rfl⟩ := mem_trunc.mp ha
    have he : (4^(n+1):ℕ)^2 = 16^(n+1) := by
      rw [← pow_mul,Nat.mul_comm, pow_mul]
      rfl
    refine mem_image.mpr ⟨b,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by simpa using hp)
    · exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hu.trans_eq he.symm)
  have hle := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
  have hc : (4:ℝ)^(n+1) ≤ 8 * cap n := by
    clear hs hle
    induction n with
    | zero => norm_num [cap,kernel]
    | succ n ih =>
      rw [pow_succ _ (n+1)]
      linarith [shift n]
  exact ((Nat.cast_le (α := ℝ)).mpr hle).trans (by simpa using hc)

theorem Rounds.of_squarefree (h : Rounds {n : ℕ | Squarefree n}) :
    Rounds Set.univ := by
  refine h.factor budget_squares (fun n _ hn => ?_)
  obtain ⟨a,b,_,_,he,ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  exact ⟨b^2,⟨b,rfl⟩,a,ha,he⟩

inductive Generated (G : Set ℕ) : ℕ → Prop
  | unit : Generated G 1
  | mul {d m : ℕ} : d ∈ G → Generated G m → Generated G (d*m)

theorem generated_count (G : Set ℕ) (X : ℕ) :
    (trunc {m | Generated G m} X).card ≤
      1 + ∑ d ∈ trunc G X, (trunc {m | Generated G m} (X/d)).card := by
  let s := {m | Generated G m}
  let T (d : ℕ) := (trunc s (X/d)).image (d * ·)
  have hs : trunc s X ⊆ ({1} : Finset ℕ) ∪ (trunc G X).biUnion T := by
    intro n hn
    obtain ⟨⟨hp,hx⟩,hm⟩ := mem_trunc.mp hn
    change Generated G n at hm
    cases hm with
    | unit => simp
    | @mul d m hd hm =>
      have hdp : 0 < d := Nat.pos_of_mul_pos_right hp
      have hmp : 0 < m := Nat.pos_of_mul_pos_left hp
      refine mem_union_right _ (mem_biUnion.mpr ⟨d,mem_trunc.mpr
        ⟨⟨hdp,(Nat.le_mul_of_pos_right _ hmp).trans hx⟩,hd⟩,
        mem_image.mpr ⟨m,mem_trunc.mpr ⟨⟨hmp,?_⟩,hm⟩,rfl⟩⟩)
      rw [Nat.le_div_iff_mul_le hdp,mul_comm]
      exact hx
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_singleton 1).le (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))))

theorem generated_loss (hb : Budget G (1/8)) (hp : ∀ d ∈ G, 1 < d) (X : ℕ) :
    ((trunc {m | Generated G m} X).card:ℝ) ≤ 4 * loss X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    have h := (Nat.cast_le (α := ℝ)).mpr (generated_count G X)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sum] at h
    refine h.trans ?_
    have hsum : ∑ d ∈ trunc G X, ((trunc {m | Generated G m} (X/d)).card:ℝ)
        ≤ ∑ d ∈ trunc G X, 4 * loss (X/d) := by
      refine sum_le_sum fun d hd => ih _ ?_
      obtain ⟨⟨hdp,hu⟩,hg⟩ := mem_trunc.mp hd
      exact Nat.div_lt_self (hdp.trans hu) (hp _ hg)
    rw [← mul_sum] at hsum
    linarith [hb.convolve X,one_le_loss X]

theorem generated_budget (hb : Budget G (1/8)) (hp : ∀ d ∈ G, 1 < d) :
    Budget {m | Generated G m} 64 := by
  refine ⟨by norm_num,fun n => ?_⟩
  have h := generated_loss hb hp (16^(n+1))
  rw [loss_pow] at h
  linarith [cap_upper n]

/-- Every bad input has an exceptional divisor whose removal stays in
the domain. This can be iterated with no bound on the number of removals. -/
theorem Rounds.strip (h : Rounds T) (hb : Budget G (1/8)) (hp : ∀ d ∈ G, 1 < d)
    (hstep : ∀ n ∈ S, 0 < n → n ∉ T → ∃ d ∈ G, d ∣ n ∧ n/d ∈ S) :
    Rounds S := by
  refine h.factor (generated_budget hb hp) ?_
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hn'
    by_cases ht : n ∈ T
    · exact ⟨1,Generated.unit,n,ht,one_mul n⟩
    obtain ⟨d,hd,hdiv,hs⟩ := hstep n hn hn' ht
    have hq : 0 < n/d := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hdiv];exact hn')
    obtain ⟨b,hb,m,hm,he⟩ := ih (n/d) (Nat.div_lt_self hn' (hp _ hd)) hs hq
    exact ⟨d*b,Generated.mul hd hb,m,hm,by rw [mul_assoc,he,Nat.mul_div_cancel' hdiv]⟩

end PrimitiveGrowth.Sparse

end
