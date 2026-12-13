module

public import Erdos892.BookLabels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery across all scales without tags for the full head height
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

theorem Window.reflect {w w' : Window} {m : Mark} (hm : Markers m)
    {p q : Slot} (hp : p.2 ∈ w.tickets) (hq : q.2 ∈ w'.tickets)
    (hu : Above w.B p.1) (hv : Above w'.B q.1)
    (hd : (w.book m).target p ∣ (w'.book m).target q) :
    w = w' ∧ p.2 = q.2 ∧ p.1 ⊆ q.1 := by
  change ((w.tag m p.2)^2 * w.pick p.2) * weight p.1 ∣
    ((w'.tag m q.2)^2 * w'.pick q.2) * weight q.1 at hd
  rw [mul_assoc,mul_assoc (w'.tag m q.2 ^ 2)] at hd
  have ht := tag_prime hm hp
  have ht' := tag_prime hm hq
  have he := (Nat.prime_dvd_prime_iff_eq ht ht').mp
    (square_label ht.pos ht'.pos (residual hq hv) hd)
  obtain ⟨hk,heq⟩ := hm.inj _ w.late _ w'.late _ (key_mem hp) _ (key_mem hq) he
  obtain ⟨hqeq,hc⟩ := Prod.mk.inj heq
  have hb : w.B = w'.B := by rw [B,B,hk,hqeq]
  rw [← he] at hd
  have hd' := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos ht.pos) hd
  have hv' : Above w.B q.1 := hb.symm ▸ hv
  have hcop := above_coprime (pick_pos hp) (pick_info hp).2.2.1 hv'
  have hdiv : w.pick p.2 ∣ w'.pick q.2 :=
    hcop.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hd')
  have hres := same_squarefree (pick_info hp).2.1 (pick_info hq).2.1 hdiv hc
  have hw := equal_window hp hq hk hqeq hres
  rw [← hres] at hd'
  have hww := hu.1.subset hv.1 (Nat.dvd_of_mul_dvd_mul_left (pick_pos hp) hd')
  subst w'
  exact ⟨rfl,w.pick_inj hp hq hres,hww⟩

def library (D : ℕ) (m : Mark) : Set Book :=
  {b | ∃ w : Window, D+4 ≤ w.k ∧ w.book m = b}

theorem library_sound {m : Mark} (hm : Markers m) {D : ℕ} (hd : 0 < D) :
    Sound D (library D m) := by
  constructor
  · rintro _ ⟨w,hw,rfl⟩
    exact Window.book_valid hm hd hw
  · rintro _ ⟨w,_,rfl⟩ _ ⟨w',_,rfl⟩ p q hp hq hu hv hd'
    obtain ⟨h,hpq,hs⟩ := Window.reflect (w := w) (w' := w') hm hp hq hu hv hd'
    exact ⟨congrArg (fun u : Window => u.book m) h,hpq,hs⟩

end PrimitiveGrowth.Blocks

end
