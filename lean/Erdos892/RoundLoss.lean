module

public import Erdos892.SparseCode
public import Erdos892.PeakCriterion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding with an absorbable error

At height X the allowed additive error has size comparable to
X/(1+log X)^2. This convention works at small heights, is stable
under the sparse-factor decomposition and will be absorbed using
the prime lower bound. The requested horizontal scale is chosen first.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

noncomputable def loss (X : ℕ) : ℝ := cap (Nat.log 16 X)

theorem loss_pos (X : ℕ) : 0 < loss X := cap_pos _

theorem loss_mono : Monotone loss := cap_mono.comp Nat.log_monotone

/-- One set for all X. The coefficient is uniform in the fractional plan. -/
def Rounds (S : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∃ c : ℝ, 0 < c ∧
    ∀ f z : ℕ → ℝ, PeakLP.Plan f z → ∃ A : Set ℕ, Primitive A ∧
      ∀ X : ℕ, ∑ n ∈ trunc S X, f n ≤ c * (((trunc A (X/D)).card:ℝ) + loss X)

variable {S T I : Set ℕ} {C : ℝ} {K : ℕ} {F : ℕ → ℕ → ℕ}

theorem log_drop {X i : ℕ} (hi : 0 < i) (hX : i ≤ X) :
    Nat.log 16 (X/i) ≤ Nat.log 16 X - Nat.log 16 i := by
  have hq : 0 < X/i := Nat.div_pos hX hi
  have hp : 16 ^ (Nat.log 16 (X/i) + Nat.log 16 i) ≤ X := by
    rw [pow_add,mul_comm]
    exact (Nat.mul_le_mul (Nat.pow_log_le_self _ hi.ne')
      (Nat.pow_log_le_self _ hq.ne')).trans (Nat.mul_div_le _ _)
  have hle := (Nat.le_log_iff_pow_le (by decide : 1 < 16) (hi.trans_le hX).ne').mpr hp
  omega

theorem Budget.convolve (h : Budget I C) (X : ℕ) :
    ∑ i ∈ trunc I X, loss (X/i) ≤ 4 * C * loss X := by
  let n := Nat.log 16 X
  have hm (i : ℕ) (hi : i ∈ trunc I X) : Nat.log 16 i ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (mem_trunc.mp hi).1.2))
  rw [← sum_fiberwise_of_maps_to hm (fun i => loss (X/i))]
  calc
    _ ≤ ∑ k ∈ range (n+1), C * (cap k * cap (n-k)) := by
        refine sum_le_sum fun k _ => ?_
        let s := (trunc I X).filter fun i => Nat.log 16 i = k
        have hs : s ⊆ trunc I (16^(k+1)) := by
          intro i hi
          obtain ⟨hi',he⟩ := mem_filter.mp hi
          obtain ⟨⟨hp,_⟩,hI⟩ := mem_trunc.mp hi'
          exact mem_trunc.mpr ⟨⟨hp,(Nat.lt_pow_of_log_lt (by decide : 1 < 16)
            (show Nat.log 16 i < k+1 by omega)).le⟩,hI⟩
        have hc : (s.card:ℝ) ≤ C * cap k :=
          ((Nat.cast_le (α := ℝ)).mpr (card_le_card hs)).trans (h.2 k)
        calc
          _ ≤ ∑ _i ∈ s, cap (n-k) := by
              refine sum_le_sum fun i hi => ?_
              obtain ⟨hi',he⟩ := mem_filter.mp hi
              obtain ⟨⟨hp,hu⟩,_⟩ := mem_trunc.mp hi'
              unfold loss
              rw [← he]
              exact cap_mono (log_drop hp hu)
          _ ≤ _ := by
              rw [sum_const,nsmul_eq_mul,← mul_assoc]
              exact mul_le_mul_of_nonneg_right hc (cap_pos _).le
    _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (convolution n) h.1.le).trans_eq
          (by change C * (4 * cap n) = 4 * C * cap n;ring)

theorem Code.count_div (h : Code I K F) (A : ℕ → Set ℕ) (X : ℕ) {D : ℕ} (hD : 0 < D) :
    ∑ i ∈ trunc I X, (trunc (A i) (X / i / (K*D))).card ≤
      (trunc (combined I F A) (X / D)).card := by
  refine h.count_le A X _ (fun i => X / i / (K*D)) (fun i hip => ?_)
  rw [Nat.le_div_iff_mul_le hD]
  have he : X/i/(K*D) ≤ X/i/(K*D) := le_rfl
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos h.pos hD),Nat.le_div_iff_mul_le hip] at he
  exact le_trans (by apply le_of_eq; ring : K*i*(X/i/(K*D))*D ≤ X/i/(K*D)*(K*D)*i) he

theorem plan_multiple {f z : ℕ → ℝ} (h : PeakLP.Plan f z) {i : ℕ} (hi : 0 < i) :
    PeakLP.Plan (fun n => f (i*n)) (fun n => z (i*n)) :=
  ⟨fun _ hn => h.box _ (Nat.mul_pos hi hn), fun _ _ ha hl hd =>
    h.step _ _ (Nat.mul_pos hi ha) (Nat.mul_lt_mul_of_pos_left hl hi)
      (Nat.mul_dvd_mul_left i hd)⟩

/-- A total mass can be split without choosing the same representation
for all inputs. Multiple representations only increase the right side. -/
theorem product_mass (hS : ∀ n ∈ S, 0 < n → ∃ i ∈ I, ∃ m ∈ T, i*m = n)
    {f z : ℕ → ℝ} (h : PeakLP.Plan f z) (X : ℕ) :
    ∑ n ∈ trunc S X, f n ≤
      ∑ i ∈ trunc I X, ∑ m ∈ trunc T (X/i), f (i*m) := by
  classical
  let s := (trunc I X).sigma fun i => trunc T (X/i)
  let g : (Σ _i : ℕ, ℕ) → ℕ := fun p => p.1*p.2
  have hc : ∀ n, ∃ p : (Σ _i : ℕ, ℕ), n ∈ trunc S X → p ∈ s ∧ g p = n := by
    intro n
    by_cases hn : n ∈ trunc S X
    · obtain ⟨⟨hp,hx⟩,hn'⟩ := mem_trunc.mp hn
      obtain ⟨i,hi,m,hm,rfl⟩ := hS n hn' hp
      have hip : 0 < i := Nat.pos_of_mul_pos_right hp
      have hmp : 0 < m := Nat.pos_of_mul_pos_left hp
      refine ⟨⟨i,m⟩,fun _ => ⟨mem_sigma.mpr ⟨mem_trunc.mpr ⟨⟨hip,
        (Nat.le_mul_of_pos_right _ hmp).trans hx⟩,hi⟩,mem_trunc.mpr ⟨⟨hmp,?_⟩,hm⟩⟩,rfl⟩⟩
      rw [Nat.le_div_iff_mul_le hip,mul_comm]
      exact hx
    · exact ⟨⟨0,0⟩, fun hh => (hn hh).elim⟩
  choose ρ hρ using hc
  have hj : Set.InjOn ρ ↑(trunc S X) := by
    intro i hi j hj he
    rw [← (hρ i hi).2,he,(hρ j hj).2]
  have ht : (trunc S X).image ρ ⊆ s := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    exact (hρ _ hn).1
  have hle := sum_le_sum_of_injOn (f := f) (g := fun p => f (g p)) ρ hj ht
    (fun n hn => le_of_eq (congrArg f (hρ n hn).2.symm))
    (fun p hp _ => h.nonneg (Nat.mul_pos
      (mem_trunc.mp (mem_sigma.mp hp).1).1.1 (mem_trunc.mp (mem_sigma.mp hp).2).1.1))
  rw [show s = (trunc I X).sigma (fun i => trunc T (X/i)) from rfl,sum_sigma] at hle
  exact hle

/-- Stability under sparse exceptional factors, including a uniform
choice of distortion before the plan and the choice of outputs. -/
theorem Rounds.factor (h : Rounds T) (hi : Budget I C)
    (hs : ∀ n ∈ S, 0 < n → ∃ i ∈ I, ∃ m ∈ T, i*m = n) : Rounds S := by
  intro D hD
  obtain ⟨K,F,hF⟩ := code_for hi
  obtain ⟨c,hc,hr⟩ := h (K*D) (Nat.mul_pos hF.pos hD)
  have hC := hi.1
  refine ⟨c*(1+4*C),by positivity,fun f z hp => ?_⟩
  have he : ∀ i : ℕ, ∃ A : Set ℕ, 0 < i → Primitive A ∧
      ∀ X : ℕ, ∑ m ∈ trunc T X, f (i*m) ≤ c * (((trunc A (X/(K*D))).card:ℝ) + loss X) := by
    intro i
    by_cases hip : 0 < i
    · obtain ⟨A,ha⟩ := hr _ _ (plan_multiple hp hip)
      exact ⟨A,fun _ => ha⟩
    · exact ⟨∅,fun hi => (hip hi).elim⟩
  choose A ha using he
  let B := combined I F A
  refine ⟨B,hF.primitive (fun i _ hip => (ha i hip).1),fun X => ?_⟩
  have hcount := (Nat.cast_le (α := ℝ)).mpr (hF.count_div A X hD)
  rw [Nat.cast_sum] at hcount
  refine (product_mass hs hp X).trans ?_
  calc
    _ ≤ ∑ i ∈ trunc I X, c * (((trunc (A i) (X/i/(K*D))).card:ℝ) + loss (X/i)) :=
      sum_le_sum fun i hi' => (ha i (mem_trunc.mp hi').1.1).2 (X/i)
    _ ≤ c * (((trunc B (X/D)).card:ℝ) + 4*C*loss X) := by
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hcount (hi.convolve X)) hc.le
    _ ≤ _ := by
      rw [mul_assoc c (1+4*C)]
      apply mul_le_mul_of_nonneg_left _ hc.le
      have hh := mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) (trunc B (X/D)).card)
      linarith [loss_pos X]

end PrimitiveGrowth.Sparse

end
