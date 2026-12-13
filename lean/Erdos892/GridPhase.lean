module

public import Erdos892.GridTile
public import Erdos892.WordBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A decreasing real threshold with progressively finer precision
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

open scoped BigOperators

def depth (a : Cell) := offset a.h + a.h

def precision (B : ℕ) (s : Profile) := max B (s.sup depth)

def Readable (B : ℕ) (s : Profile) :=
  ∀ a ∈ s, offset a.h ≤ B ∨ ∃ b ∈ s, b.h < a.h ∧ offset a.h ≤ b.h

noncomputable def tick (d : Digit) : ℝ := ((d.2:ℝ)+1) / 2^depth d.1

noncomputable def phase (B j : ℕ) (u : Word) : ℝ :=
  (j:ℝ) / 2^B - ∑ d ∈ u, tick d

variable {a : Cell} {s t : Profile} {u v : Word} {B E i : ℕ}

theorem tick_positive (d : Digit) : 0 < tick d := by unfold tick;positivity

theorem ticks (a : Cell) :
    (a.size:ℝ) / 2^depth a = delta a.h := by
  rw [Cell.size,depth,delta,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

theorem tick_le (hi : i < a.size) : tick (a,i) ≤ delta a.h := by
  rw [← ticks a]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show i+1 ≤ a.size from hi)

theorem phase_anti (B j : ℕ) (h : u ⊆ v) : phase B j v ≤ phase B j u := by
  unfold phase
  exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (tick_positive _).le)) _

theorem phase_insert (B j : ℕ) (ha : a ∉ s) (hu : u ∈ words s) (i : ℕ) :
    phase B j (insert (a,i) u) = phase B j u - tick (a,i) := by
  have hn : (a,i) ∉ u := fun h => ha (cell_mem hu h)
  rw [phase,phase,sum_insert hn]
  ring

theorem base_le (B : ℕ) (s : Profile) : B ≤ precision B s := le_max_left _ _

theorem height_le_precision (B : ℕ) (ha : a ∈ s) : a.h ≤ precision B s :=
  (Nat.le_add_left _ _).trans ((le_sup (f := depth) ha).trans (le_max_right _ _))

theorem pop_readable (hr : Readable B s) (hm : ∀ b ∈ s, b.h ≤ a.h) :
    Readable B (s.erase a) := by
  intro b hb
  rcases hr b (mem_of_mem_erase hb) with h | ⟨c,hc,hl,he⟩
  · exact .inl h
  · have hlt := hl.trans_le (hm b (mem_of_mem_erase hb))
    exact .inr ⟨c,mem_erase.mpr ⟨fun heq => by rw [heq] at hlt;omega,hc⟩,hl,he⟩

theorem onset (hr : Readable B s) (ha : a ∈ s) :
    offset a.h ≤ precision B (s.erase a) := by
  rcases hr a ha with h | ⟨b,hb,hl,he⟩
  · exact h.trans (base_le _ _)
  · exact he.trans (height_le_precision _ (mem_erase.mpr ⟨fun heq => by rw [heq] at hl;omega,hb⟩))

theorem top_depth (hb : B ≤ a.h) (hm : ∀ b ∈ s, b.h ≤ a.h) :
    precision B s ≤ depth a := by
  unfold precision
  refine max_le (hb.trans (Nat.le_add_left _ _)) (Finset.sup_le ?_)
  exact fun b h => Nat.add_le_add (offset_mono (hm b h)) (hm b h)

theorem precision_eq (hb : B ≤ a.h) (ha : a ∈ s) (hm : ∀ b ∈ s, b.h ≤ a.h) :
    precision B s = depth a :=
  le_antisymm (top_depth hb hm) ((le_sup ha).trans (le_max_right _ _))

theorem grid_depth (hlo : offset a.h ≤ E) (hhi : E ≤ depth a)
    (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hz : ∀ x, 2 - delta a.h ≤ x → g x = 0) :
    grid (2^depth a) g ≤
      𝔼 i ∈ range a.size, grid (2^E) (fun x => g (x - tick (a,i))) := by
  have ht : (2:ℕ)^E * 2^(depth a-E) = 2^depth a := by rw [← pow_add,Nat.add_sub_of_le hhi]
  have hr : (2:ℕ)^(E-offset a.h) * 2^(depth a-E) = a.size := by
    rw [← pow_add,Cell.size,show (E-offset a.h)+(depth a-E)=a.h by unfold depth at *;omega]
  have hz' : ∀ x : ℝ, 2 - (a.size:ℝ)/(↑((2:ℕ)^depth a)) ≤ x → g x = 0 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,ticks]
    exact hz
  have h := refine_grid (by positivity) (by positivity) (by positivity) ht hr g hg hz'
  simpa only [Nat.cast_pow,Nat.cast_ofNat,tick] using h

def rows (B : ℕ) := range (2 * 2^B)

theorem rows_ne (B : ℕ) : (rows B).Nonempty :=
  ⟨0,mem_range.mpr (by positivity)⟩

theorem phase_grid (hr : Readable B s) (hb : ∀ a ∈ s, B ≤ a.h)
    (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hz : ∀ x, 2 - cost s ≤ x → g x = 0) :
    grid (2^precision B s) g ≤
      𝔼 u ∈ words s, 𝔼 j ∈ rows B, g (phase B j u) := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [precision,words_empty,phase,grid,rows]
    obtain ⟨a,ha,hm⟩ := exists_max_image s Cell.h hs
    let t := s.erase a
    have hn : a ∉ t := notMem_erase _ _
    have ht : t ⊂ s := erase_ssubset ha
    have he : insert a t = s := insert_erase ha
    have hc : cost s = delta a.h + cost t := he ▸ cost_insert hn
    have hm' := top_depth (hb a ha) (s := t) (fun b h => hm _ (ht.1 h))
    have hz' : ∀ x, 2 - delta a.h ≤ x → g x = 0 := by
      intro x hx
      exact hz x (by linarith [cost_nonneg t])
    rw [precision_eq (hb a ha) ha hm]
    refine (grid_depth (onset hr ha) hm' g hg hz').trans ?_
    rw [← he,erase_insert hn,words_step hn]
    refine expect_le_expect fun i hi => ?_
    have hz'' : ∀ x, 2 - cost t ≤ x → g (x - tick (a,i)) = 0 := by
      intro x hx
      apply hz
      linarith [tick_le (a := a) (mem_range.mp hi)]
    have hlow : ∀ b ∈ t, B ≤ b.h := fun b h => hb _ (ht.1 h)
    refine (ih t ht (pop_readable hr hm) hlow _ (fun _ => hg _) hz'').trans_eq ?_
    exact expect_congr rfl fun u hu => expect_congr rfl fun j _ =>
      congrArg g (phase_insert B j hn hu i).symm

end PrimitiveGrowth.Blocks

end
