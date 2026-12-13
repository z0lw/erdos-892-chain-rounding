module

public import Erdos892.WindowBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A disjoint alphabet of short prime cells

At height h, take complete groups of 2^h primes within an interval
of width 4^h. No assumption on primes in short intervals is needed.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def slice (h c : ℕ) := (band h).filter fun p => p / 4^h = c

noncomputable def point (h c i : ℕ) : ℕ :=
  if hi : i < (slice h c).card then
    ((slice h c).orderIsoOfFin rfl ⟨i,hi⟩).val
  else 0

theorem point_mem {h c i : ℕ} (hi : i < (slice h c).card) :
    point h c i ∈ slice h c := by
  unfold point
  rw [dite_eq_left hi]
  exact Subtype.property _

theorem point_inj {h c i j : ℕ} (hi : i < (slice h c).card)
    (hj : j < (slice h c).card) (he : point h c i = point h c j) : i = j := by
  unfold point at he
  rw [dite_eq_left hi,dite_eq_left hj] at he
  exact congrArg Fin.val (((slice h c).orderIsoOfFin rfl).injective (Subtype.ext he))

theorem point_surj {h c p : ℕ} (hp : p ∈ slice h c) :
    ∃ i < (slice h c).card, point h c i = p := by
  obtain ⟨i,hi⟩ := ((slice h c).orderIsoOfFin rfl).surjective ⟨p,hp⟩
  refine ⟨i.val,i.isLt,?_⟩
  unfold point
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val hi

theorem slice_bound {h p : ℕ} (hp : p ∈ band h) : p / 4^h < 16*4^h := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),mul_assoc,← mul_pow]
  simpa only [pow_succ',show 4*4 = (16:ℕ) from rfl] using (band_bounds hp).2

@[ext] structure Cell where
  h : ℕ
  c : ℕ
  q : ℕ
  valid : q < (slice h c).card / 2^h
  deriving DecidableEq

namespace Cell

def size (a : Cell) : ℕ := 2^a.h

theorem size_pos (a : Cell) : 0 < a.size := by unfold size;positivity

noncomputable def letter (a : Cell) (i : ℕ) : ℕ :=
  point a.h a.c (a.size * a.q + i)

theorem index_lt {a : Cell} {i : ℕ} (hi : i < a.size) :
    a.size * a.q + i < (slice a.h a.c).card := by
  have h : (a.q+1)*a.size ≤ (slice a.h a.c).card :=
    (Nat.le_div_iff_mul_le a.size_pos).mp a.valid
  rw [mul_comm, Nat.mul_succ] at h
  omega

theorem mem {a : Cell} {i : ℕ} (hi : i < a.size) :
    letter a i ∈ slice a.h a.c := point_mem (index_lt hi)

theorem prime {a : Cell} {i : ℕ} (hi : i < a.size) : (letter a i).Prime :=
  (mem_band.mp (mem_filter.mp (mem hi)).1).1

theorem level {a : Cell} {i : ℕ} (hi : i < a.size) : height (letter a i) = a.h :=
  (mem_band.mp (mem_filter.mp (mem hi)).1).2

theorem place {a : Cell} {i : ℕ} (hi : i < a.size) : letter a i / 4^a.h = a.c :=
  (mem_filter.mp (mem hi)).2

theorem near {a : Cell} {i j : ℕ} (hi : i < a.size) (hj : j < a.size) :
    letter a i < letter a j + 4^a.h := by
  have h := Nat.lt_div_mul_add (a := letter a i) (by positivity : 0 < 4^a.h)
  rw [place hi,← place hj] at h
  exact h.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

theorem unique {a b : Cell} {i j : ℕ} (hi : i < a.size) (hj : j < b.size)
    (he : letter a i = letter b j) : a = b ∧ i = j := by
  have hh := (level hi).symm.trans ((congrArg height he).trans (level hj))
  have hc : a.c = b.c := by rw [← place hi,he,hh,place hj]
  have he' := index_lt hi
  unfold letter at he
  rw [hh,hc] at he he'
  have hs : a.size = b.size := by rw [size,size,hh]
  have eq := point_inj he' (index_lt hj) he
  rw [hs] at eq hi
  have hq := congrArg (fun n => n / b.size) eq
  rw [Nat.mul_add_div b.size_pos,Nat.mul_add_div b.size_pos,
    Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj] at hq
  have hq' : a.q = b.q := by omega
  rw [hq'] at eq
  exact ⟨Cell.ext hh hc hq',Nat.add_left_cancel eq⟩

end Cell

noncomputable def remnants (h c : ℕ) :=
  let N := (slice h c).card
  (Ico (2^h * (N/2^h)) N).image (point h c)

noncomputable def omitted (h : ℕ) :=
  (range (16*4^h)).biUnion (remnants h)

theorem rem_count (h c : ℕ) : (remnants h c).card ≤ 2^h := by
  unfold remnants
  refine card_image_le.trans ?_
  rw [Nat.card_Ico]
  let N := (slice h c).card
  have hr := Nat.mod_lt N (by positivity : 0 < (2:ℕ)^h)
  change N - 2^h * (N/2^h) ≤ 2^h
  rw [← Nat.mod_eq_sub_mul_div]
  exact hr.le

theorem omitted_count (h : ℕ) : (omitted h).card ≤ 16 * 8^h := by
  refine card_biUnion_le.trans ((sum_le_sum fun c _ => rem_count h c).trans ?_)
  rw [sum_const,card_range,smul_eq_mul,mul_assoc,← mul_pow]
  exact le_rfl

theorem omitted_band {h p : ℕ} (hp : p ∈ omitted h) : p ∈ band h := by
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  exact (mem_filter.mp (point_mem (mem_Ico.mp hi).2)).1

theorem represented {p : ℕ} (hp : p.Prime) (hm : p ∉ omitted (height p)) :
    ∃ a : Cell, ∃ i < a.size, a.letter i = p := by
  let h := height p
  let c := p/4^h
  have hb : p ∈ band h := mem_band.mpr ⟨hp,rfl⟩
  have hs : p ∈ slice h c := mem_filter.mpr ⟨hb,rfl⟩
  obtain ⟨i,hi,he⟩ := point_surj hs
  have hv : i / 2^h < (slice h c).card / 2^h := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm]
    by_contra! hn
    exact hm (mem_biUnion.mpr ⟨c,mem_range.mpr (slice_bound hb),
      mem_image.mpr ⟨i,mem_Ico.mpr ⟨hn,hi⟩,he⟩⟩)
  refine ⟨⟨h,c,i / 2^h,hv⟩,i % 2^h,Nat.mod_lt _ (by positivity),?_⟩
  change point h c (2^h * (i/2^h) + i%2^h) = p
  rw [Nat.div_add_mod,he]

theorem omitted_budget : Budget (exceptional omitted start) (1/8) := by
  apply tail_budget (a := 1) le_rfl (by decide)
  · intro h _ p hp
    rw [one_mul]
    exact (band_bounds (omitted_band hp)).1
  · intro h hh
    refine (Nat.mul_le_mul (omitted_count h) (cube_le hh)).trans ?_
    rw [one_mul,mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_right _ (by decide : 16 ≤ 4096)

theorem omitted_large : ∀ p ∈ exceptional omitted start, 1 < p :=
  tail_large fun _ _ _ hp => (band_bounds (omitted_band hp)).1

end PrimitiveGrowth.Blocks

end
