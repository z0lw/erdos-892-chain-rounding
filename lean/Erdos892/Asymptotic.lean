module

public import Erdos892.Markers
import all Erdos892.Placement
public import Erdos892.Growth
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Asymptotic placement on every faster growing target

Both limiting statements are expressed with integer quantifiers.
The sequence given for a target does not depend on the accuracy.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth

/-- On positive inputs this says xᵢ / bᵢ tends to infinity. -/
def Outgrows (x b : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ i ≥ N, M * b i ≤ x i

/-- On positive inputs this says cᵢ ≥ xᵢ for all i and cᵢ / xᵢ tends to 1.
For each positive m we require eventual relative error at most 1/m. -/
def Fits (c x : ℕ → ℕ) : Prop :=
  (∀ i, x i ≤ c i) ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, m * c i ≤ (m+1) * x i

private theorem fourth_bound (j : ℕ) (hj : 64 ≤ j) : 131072*(j+2)^4 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    have h : (j+1+2)^4 ≤ (j+2)^4*2 := by
      nlinarith [Nat.mul_le_mul_right (j^3) hj, Nat.mul_le_mul_right (j^2) hj,
        Nat.mul_le_mul_right j hj]
    exact (Nat.mul_le_mul_left 131072 h).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih)

private theorem close_squares {m r s : ℕ} (h1 : r ≤ s) (h2 : s ≤ r+r)
    (h3 : 3*m*(s-r) ≤ r) : m*s^2 ≤ (m+1)*r^2 := by
  have h4 : r + s ≤ 3 * r := by omega
  have h5 : r + (s-r) = s := by omega
  calc
    _ = m*r^2 + m*(s-r)*(r+s) := by
      have ht := congrArg (fun x => m*x*(r+s)) h5
      nlinarith only [ht]
    _ ≤ m*r^2 + m*(s-r)*(3*r) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h4) _
    _ = m*r^2 + (3*m*(s-r))*r := by ring
    _ ≤ m*r^2 + r*r := Nat.add_le_add_left (Nat.mul_le_mul_right r h3) _
    _ = _ := by ring

/-- A *single* primitive set supplies labels for all accuracies and
for all scales, using the explicit short interval result. -/
theorem common_labels :
    ∃ I : Set ℕ, Primitive I ∧ ∀ m r : ℕ, 2^(64 + 3*m) ≤ r →
      ∃ s ∈ I, r < s ∧ m*s^2 ≤ (m+1)*r^2 := by
  obtain ⟨I, hI, hw⟩ := short_intervals
  refine ⟨I, hI, fun m r hr => ?_⟩
  let j := Nat.log 2 r
  have hj : 64 + 3*m ≤ j := Nat.le_log_of_pow_le (by decide) hr
  have hx : 2^j ≤ r := Nat.pow_log_le_self 2
    ((pow_pos (by decide) _).trans_le hr).ne'
  obtain ⟨s, hs, hs1, hs2⟩ := hw j (by omega) r hx
    (Nat.lt_pow_succ_log_self (by decide) r).le
  have h : s-r ≤ 131072*(j+2)^3 := by omega
  have hd : (j+2)*(s-r) ≤ r := calc
    _ ≤ (j+2)*(131072*(j+2)^3) := Nat.mul_le_mul_left _ h
    _ = 131072*(j+2)^4 := by ring
    _ ≤ _ := (fourth_bound j (by omega)).trans hx
  have h1 : s-r ≤ r := (Nat.le_mul_of_pos_left _ (by omega : 0 < j+2)).trans hd
  exact ⟨s, hs, hs1, close_squares hs1.le (by omega)
    ((Nat.mul_le_mul_right (s-r) (show 3*m ≤ j+2 by omega)).trans hd)⟩

/-- Take the first available label above the integer square root of x / y.
No accuracy parameter occurs in the definition. -/
private noncomputable def nextLabel (I : Set ℕ) (x y : ℕ) : ℕ :=
  sInf {s : ℕ | s ∈ I ∧ Nat.sqrt (x/y) < s}

private theorem next_spec {I : Set ℕ}
    (hw : ∀ m r : ℕ, 2^(64+3*m) ≤ r → ∃ s ∈ I, r < s ∧ m*s^2 ≤ (m+1)*r^2)
    (x y : ℕ) (hy : 0 < y) :
    nextLabel I x y ∈ I ∧ x < nextLabel I x y ^ 2 * y ∧
      ∀ m : ℕ, (2^(64+3*m))^2 * y ≤ x →
        m * (nextLabel I x y ^ 2 * y) ≤ (m+1)*x := by
  let r := Nat.sqrt (x/y)
  let S := {s : ℕ | s ∈ I ∧ r < s}
  have hne : S.Nonempty := by
    obtain ⟨s, hs, hs', _⟩ := hw 0 (max r (2^(64+3*0))) (le_max_right _ _)
    exact ⟨s, hs, (le_max_left _ _).trans_lt hs'⟩
  have hh : nextLabel I x y ∈ S := Nat.sInf_mem hne
  refine ⟨hh.1, (Nat.div_lt_iff_lt_mul hy).mp (Nat.sqrt_lt'.mp hh.2), ?_⟩
  intro m hm
  have hr : 2^(64+3*m) ≤ r := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hy).mpr hm)
  obtain ⟨s, hs, hs', he⟩ := hw m r hr
  have hl : nextLabel I x y ≤ s := Nat.sInf_le (s := S) ⟨hs, hs'⟩
  calc
    _ = m * nextLabel I x y ^ 2 * y := by rw [mul_assoc]
    _ ≤ m * s ^ 2 * y :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
    _ ≤ (m+1)*r^2*y := Nat.mul_le_mul_right _ he
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hy).mp (Nat.sqrt_le' _))

private theorem prefix_fits {x z : ℕ → ℕ} (hx : StrictMono x)
    (h : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, m * z i ≤ (m+1) * x i) (m : ℕ) :
    ∃ K : ℕ, ∀ i ≥ K, ∀ j ≤ i, m * z j ≤ (m+1)*x i := by
  obtain ⟨N, hN⟩ := h m
  refine ⟨∑ j ∈ range N, m * z j, fun i hi j hj => ?_⟩
  rcases lt_or_ge j N with hlt | hge
  · have hs : m * z j ≤ ∑ l ∈ range N, m * z l :=
      single_le_sum (f := fun l => m * z l) (fun _ _ => Nat.zero_le _) (mem_range.mpr hlt)
    exact hs.trans (hi.trans ((hx.id_le i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  · exact (hN _ hge).trans (Nat.mul_le_mul_left _ (hx.monotone hj))

private theorem sorted_fit {z x : ℕ → ℕ} (hz : ∀ i, 0 < z i)
    (hd : ∀ i j, z i ∣ z j → i = j) (hx : StrictMono x) (hf : Fits z x) :
    ∃ c : ℕ → ℕ, IsPrimitiveSeq c ∧ Fits c x := by
  have hinj : Function.Injective z := fun i j he => hd i j (dvd_of_eq he)
  let U : ℕ → ℝ := fun i => ∑ j ∈ range (i+1), (z j : ℝ)
  have hu : Monotone U := by
    intro i j hij
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hij))
      (fun _ _ _ => Nat.cast_nonneg _)
  have hut (i : ℕ) : (z i : ℝ) ≤ U i :=
    single_le_sum (f := fun l => (z l : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (mem_range.mpr (Nat.lt_succ_self _))
  obtain ⟨c, hc, hr, hb⟩ := reorder hz hd (L := fun i => (x i : ℝ))
    (fun _ _ hij => Nat.cast_le.mpr (hx.monotone hij)) hu
    (fun i => ⟨Nat.cast_le.mpr (hf.1 i), hut i⟩)
  refine ⟨c, hc, fun i => Nat.cast_le.mp (hb i).1, fun m => ?_⟩
  obtain ⟨K, hk⟩ := prefix_fits hx hf.2 m
  refine ⟨K, fun i hi => ?_⟩
  obtain ⟨j, hj, k, hk', he⟩ := prefix_collision hinj hr.symm.subset i
  have hle : c i ≤ z j := he.symm ▸ hc.1.monotone hk'
  exact (Nat.mul_le_mul_left m hle).trans (hk _ hi _ hj)

/-- Every strictly increasing target that outgrows an admissible input
admits a single asymptotic match from above. -/
theorem asymptotic_of_majorant {b x : ℕ → ℕ} (hb : HasMajorant b)
    (hx : StrictMono x) (hxb : Outgrows x b) :
    ∃ c : ℕ → ℕ, IsPrimitiveSeq c ∧ Fits c x := by
  obtain ⟨a, ha, D, _, hd⟩ := growth_iff_nat.mp hb
  obtain ⟨f, hf, href⟩ := squarefree_encoding
  obtain ⟨I, hI, hw⟩ := common_labels
  let s := fun i => nextLabel I (x i) (f (a i))
  let z := fun i => (s i)^2 * f (a i)
  have hfa (i : ℕ) := hf (a i) (ha.2.1 i)
  have hs (i : ℕ) := next_spec hw (x i) (f (a i)) ((Nat.zero_le _).trans_lt (hfa i).1)
  have hz (i : ℕ) : 0 < z i := (Nat.zero_le _).trans_lt (hs i).2.1
  have hdv (i j : ℕ) (h : z i ∣ z j) : i = j := by
    have hi : s i ∈ I := (hs i).1
    have hj : s j ∈ I := (hs j).1
    have he : s i = s j := hI.2 _ hi _ hj
      (square_label (hI.1 _ hi) (hI.1 _ hj) (hfa j).2.2 h)
    dsimp only [z] at h
    rw [← he] at h
    have had := href _ _ (ha.2.1 i) (ha.2.1 j)
      ((Nat.mul_dvd_mul_iff_left (pow_pos (hI.1 _ hi) 2)).mp h)
    exact by_contra (fun hne => ha.2.2 i j hne had)
  refine sorted_fit hz hdv hx ⟨fun i => (hs i).2.1.le, fun m => ?_⟩
  let W := (2^(64+3*m))^2
  obtain ⟨N, hn⟩ := hxb (W*16384*D)
  refine ⟨N, fun i hi => (hs i).2.2 m ?_⟩
  calc
    W * f (a i) ≤ W * (16384 * a i) := Nat.mul_le_mul_left _ (hfa i).2.1
    _ ≤ W * (16384 * (D * b i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hd i))
    _ = W*16384*D*b i := by ring
    _ ≤ x i := hn _ hi

private theorem best_mono {b : ℕ → ℕ} (hp : ∀ i, 0 < b i) :
    Monotone (best b) := by
  intro i j hij
  obtain ⟨hd, A, hA, ha⟩ := best_reaches hp j
  exact best_le ⟨hd, A, hA, fun _ hi => ha _ (hi.trans hij)⟩

private theorem best_unbounded {b : ℕ → ℕ} (hp : ∀ i, 0 < b i)
    (hb : ¬HasMajorant b) (M : ℕ) : ∃ j, M < best b j := by
  by_contra! h
  exact hb (majorant_of_reaches (Nat.succ_pos M)
    (fun l => reaches_mono (best_reaches hp l) ((h l).trans (Nat.le_succ M))))

private theorem fit_majorant {c x : ℕ → ℕ} (hc : IsPrimitiveSeq c) (hf : Fits c x)
    (hp : ∀ i, 0 < x i) : HasMajorant x := by
  obtain ⟨N, hn⟩ := hf.2 1
  refine growth_iff_nat.mpr ⟨c, hc, 2+c N, by omega, fun i => ?_⟩
  rcases lt_or_ge i N with h | h
  · exact (hc.1 h).le.trans ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (hp i)))
  · have h2 : c i ≤ 2 * x i := by simpa using hn i h
    exact h2.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- If b fails, there is a faster growing target that fails even the
one-sided domination condition. Only the optimal dilation through index i
is used when defining its i-th entry. -/
theorem faster_obstruction {b : ℕ → ℕ} (hm : StrictMono b) (hp : ∀ i, 0 < b i)
    (hb : ¬HasMajorant b) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ i, 0 < x i) ∧ Outgrows x b ∧ ¬HasMajorant x := by
  let L := fun i => Nat.sqrt (best b i) + 1
  have hL : Monotone L := fun _ _ h => Nat.succ_le_succ (Nat.sqrt_le_sqrt (best_mono hp h))
  have hpos (i : ℕ) : 0 < L i := Nat.succ_pos _
  let x := fun i => L i * b i
  have hmx : StrictMono x := by
    intro i j hij
    exact (Nat.mul_lt_mul_of_pos_left (hm hij) (hpos i)).trans_le
      (Nat.mul_le_mul_right _ (hL hij.le))
  refine ⟨x, hmx, fun i => Nat.mul_pos (hpos i) (hp i), ?_, ?_⟩
  · intro M
    obtain ⟨j, hj⟩ := best_unbounded hp hb (M^2)
    have hM : M ≤ L j := (Nat.le_sqrt'.mpr hj.le).trans (Nat.le_succ _)
    exact ⟨j, fun i hi => Nat.mul_le_mul_right _ (hM.trans (hL hi))⟩
  · intro hg
    obtain ⟨a, ha, C, hc, hax⟩ := growth_iff_nat.mp hg
    obtain ⟨l, hl⟩ := best_unbounded hp hb ((2*C+2)^2)
    have hr : Reaches b l (C*L l) := by
      refine ⟨Nat.mul_pos hc (hpos l), Set.range a, primitive_range ha, fun i hi => ?_⟩
      apply trunc_range_lower ha
      exact (hax i).trans (by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hL hi)))
    have h1 := best_le hr
    have h2 : 2*C+2 ≤ Nat.sqrt (best b l) := Nat.le_sqrt'.mpr hl.le
    have h3 := Nat.sqrt_le' (best b l)
    dsimp only [L] at h1
    nlinarith [Nat.mul_le_mul_right (Nat.sqrt (best b l)) h2]

/-- A second strengthening with a single output sequence for all
relative tolerances, and no choice of dilation in its conclusion. -/
theorem asymptotic_placement (b : ℕ → ℕ) (hm : StrictMono b) (hp : ∀ i, 0 < b i) :
    Uniform (growthNumber b) ↔
      ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) → Outgrows x b →
        ∃ c : ℕ → ℕ, IsPrimitiveSeq c ∧ Fits c x := by
  rw [← growth_numbers_iff hp]
  refine ⟨fun h _ hx _ hxb => asymptotic_of_majorant h hx hxb, ?_⟩
  intro h
  by_contra hb
  obtain ⟨x, hx, hpx, hxb, hn⟩ := faster_obstruction hm hp hb
  obtain ⟨c, hc, hf⟩ := h x hx hpx hxb
  exact hn (fit_majorant hc hf hpx)

end PrimitiveGrowth

end
