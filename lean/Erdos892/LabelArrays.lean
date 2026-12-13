module

public import Erdos892.LabelSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Injective assignments of tickets and prime markers
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

theorem assignFin {α : Type*} {s : Finset α} {t : Finset ℕ} (h : s.card ≤ t.card) :
    ∃ f : α → ℕ, (∀ a ∈ s, f a ∈ t) ∧ Set.InjOn f ↑s := by
  classical
  rw [← Fintype.card_coe,← Fintype.card_coe] at h
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le h)
  let f (x : α) := if hx : x ∈ s then (e ⟨x,hx⟩).val else 0
  refine ⟨f,fun a ha => ?_,fun x hx y hy he => ?_⟩
  · simp only [f,dite_eq_left ha]
    exact (e _).property
  · change x ∈ s at hx
    change y ∈ s at hy
    simp only [f,dite_eq_left hx,dite_eq_left hy] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))

namespace Window

noncomputable def copies (w : Window) := w.heads.card / (rows w.B).card + 1
noncomputable def tickets (w : Window) : Finset Ticket := range w.copies ×ˢ rows w.B

theorem ticket_count (w : Window) :
    w.heads.card ≤ w.tickets.card ∧ w.tickets.card ≤ w.stock.card := by
  rw [tickets,card_product,card_range,copies,Nat.succ_mul]
  have h := Nat.div_add_mod' w.heads.card (rows w.B).card
  have hu := Nat.mod_lt w.heads.card (card_pos.mpr (rows_ne w.B))
  have := w.stock_enough
  omega

theorem assigned (w : Window) :
    ∃ f : Ticket → ℕ, (∀ a ∈ w.tickets, f a ∈ w.stock) ∧ Set.InjOn f ↑w.tickets :=
  assignFin w.ticket_count.2

noncomputable def pick (w : Window) := w.assigned.choose

theorem pick_mem {w : Window} {r : Ticket} (hr : r ∈ w.tickets) : w.pick r ∈ w.stock :=
  w.assigned.choose_spec.1 _ hr

theorem pick_inj (w : Window) : Set.InjOn w.pick ↑w.tickets :=
  w.assigned.choose_spec.2

end Window

def keys (k : ℕ) : Finset (ℕ × ℕ) :=
  range (16^12*k) ×ˢ range (limit k + 1)

theorem key_count {k : ℕ} (hk : 64 ≤ k) :
    (keys k).card * 16 * (k+1) * (k+2) ≤ 16^k := by
  rw [keys,card_product,card_range,card_range]
  have ha : limit k + 1 ≤ 16^6*k := by unfold limit;omega
  have hb : k+1 ≤ 2*k := by omega
  have hc : k+2 ≤ 2*k := by omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 16
    (Nat.mul_le_mul_left (16^12*k) ha)) hb) hc).trans ?_
  have hh : k^4 ≤ 2^k := fourth_pow (by omega)
  calc
    _ = (2:ℕ)^78 * k^4 := by ring
    _ ≤ 2^78 * 2^k := Nat.mul_le_mul_left _ hh
    _ ≤ 16^k := by
      rw [← pow_add,show 16 = (2:ℕ)^4 by decide,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem key_room {P : ℕ → Finset ℕ} (hp : Reserve P) {k : ℕ} (hk : 64 ≤ k) :
    (keys k).card ≤ (P k).card := by
  have h := hp.min k (by omega)
  have hc : ((keys k).card:ℝ) * 16 * (k+1:ℝ) * (k+2:ℝ) ≤ 16^k := by
    exact_mod_cast key_count hk
  have he : ((keys k).card:ℝ) ≤ cap k / 16 := by
    unfold cap kernel
    field_simp
    linarith
  exact_mod_cast he.trans h

abbrev Mark := ℕ → ℕ × ℕ → ℕ

structure Markers (m : Mark) : Prop where
  prime : ∀ k, 64 ≤ k → ∀ x ∈ keys k, (m k x).Prime
  small : ∀ k, 64 ≤ k → ∀ x ∈ keys k, m k x ≤ 16^(k+1)
  inj : ∀ k, 64 ≤ k → ∀ l, 64 ≤ l → ∀ x ∈ keys k, ∀ y ∈ keys l,
    m k x = m l y → k = l ∧ x = y

theorem markers : ∃ m : Mark, Markers m := by
  obtain ⟨P,hp⟩ := reserve_exists
  have h : ∀ k, ∃ f : ℕ × ℕ → ℕ, 64 ≤ k →
      (∀ x ∈ keys k, f x ∈ P k) ∧ Set.InjOn f ↑(keys k) := by
    intro k
    by_cases hk : 64 ≤ k
    · obtain ⟨f,hf⟩ := assignFin (key_room hp hk)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨fun _ => 0,fun h => (hk h).elim⟩
  choose m hm using h
  refine ⟨m,?_,?_,?_⟩
  · intro k hk x hx
    exact (hp.window k (m k x) ((hm k hk).1 x hx)).2.1
  · intro k hk x hx
    exact (hp.window k (m k x) ((hm k hk).1 x hx)).2.2.2
  intro k hk l hl x hx y hy he
  have h1 := (hm k hk).1 x hx
  rw [he] at h1
  have hkl := hp.unique h1 ((hm l hl).1 _ hy)
  subst l
  exact ⟨rfl,(hm k hk).2 hx hy he⟩

end PrimitiveGrowth.Blocks

end
