module

public import Erdos892.Assembly
public import Erdos892.RoundAnchor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Windows of jump heights and sizes of the leading factors

Here the unit width is a fixed small fraction of the bottom height
in a scale. Leading factors in one book all have the same height v.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

def width (k : ℕ) := 16^(8*k-4)
def startAt (k q : ℕ) := q * width k
def allowance (k : ℕ) := 16^6 * k^2

theorem width_pos (k : ℕ) : 0 < width k := by unfold width;positivity

theorem width_low {k : ℕ} (hk : 64 ≤ k) : 16^4 * width k = 16^(8*k) := by
  rw [width,← pow_add]
  congr 1
  omega

theorem width_high {k : ℕ} (hk : 64 ≤ k) : 16^12 * width k = 16^(8*(k+1)) := by
  rw [width,← pow_add]
  congr 1
  omega

theorem k_small {k : ℕ} (hk : 64 ≤ k) : k^2 ≤ 16^k := by
  exact (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 4)).trans
    ((fourth_pow (by omega)).trans (Nat.pow_le_pow_left (by decide) k))

theorem allowance_le {k : ℕ} (hk : 64 ≤ k) : allowance k + 1 ≤ 16^(2*k) := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 16) (show 7 ≤ k by omega)
  have hp : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 16^7 * k^2 := by unfold allowance;omega
    _ ≤ 16^k * 16^k := Nat.mul_le_mul ht (k_small hk)
    _ = _ := by rw [two_mul,pow_add]

theorem fits_width {k : ℕ} (hk : 64 ≤ k) : allowance k + 1 ≤ width k :=
  (allowance_le hk).trans (Nat.pow_le_pow_right (by decide) (show 2*k ≤ 8*k-4 by omega))

theorem offset_allowance {k H : ℕ} (hk : 64 ≤ k) (hu : H < 16^(8*(k+1))) :
    2 * (2 * offset H)^2 ≤ allowance k := by
  have he := height_bound hu.le
  have h : 2 * offset H ≤ 512*k := by unfold offset;omega
  refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide : 2*512^2 ≤ 16^6)

structure Window where
  k : ℕ
  q : ℕ
  v : ℕ
  late : 64 ≤ k
  low : 16^4 ≤ q
  high : q < 16^12
  floor : startAt k q ≤ v
  ceiling : v ≤ startAt k q + 2 * width k

namespace Window

def B (w : Window) := startAt w.k w.q
def scale (w : Window) := w.v - 3*w.k
def Y (w : Window) := 16^w.scale

variable (w : Window)

theorem many : 16^4 * width w.k ≤ w.B :=
  Nat.mul_le_mul_right _ w.low

theorem base_low : 16^(8*w.k) ≤ w.B := (width_low w.late).symm.le.trans w.many

theorem base_high : w.B < 16^(8*(w.k+1)) := by
  rw [← width_high w.late]
  exact Nat.mul_lt_mul_of_pos_right w.high (width_pos _)

theorem base_large : start ≤ w.B := by
  refine le_trans ?_ w.base_low
  exact (by decide : start ≤ 16^7).trans (Nat.pow_le_pow_right (by decide)
    (by have := w.late;omega))

theorem base_long : 100*w.k ≤ w.B := by
  have hk := w.late
  have hl : 100*w.k ≤ 16^(2*w.k) := by
    rw [two_mul,pow_add]
    refine Nat.mul_le_mul ((by decide : 100 ≤ 16^2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    exact (show w.k ≤ w.k^2 by nlinarith).trans (k_small hk)
  exact hl.trans ((Nat.pow_le_pow_right (by decide) (by omega : 2*w.k ≤ 8*w.k)).trans w.base_low)

theorem le_v : w.B ≤ w.v := w.floor

theorem short : w.v ≤ w.B + 2*width w.k := w.ceiling

theorem v_le : w.v ≤ 2*w.B := by
  have := w.many
  have := w.short
  omega

theorem v_high : height w.v ≤ 8*(w.k+1)+1 := by
  apply height_bound
  rw [pow_succ']
  have := w.v_le
  have := w.base_high
  omega

theorem B_pos : 0 < w.B := start_pos.trans w.base_large

theorem scale_eq : w.scale + 3*w.k = w.v := by
  have := w.base_long
  have := w.le_v
  unfold scale
  omega

theorem Y_pos : 0 < w.Y := by unfold Y;positivity

theorem Y_eq : w.Y * 16^(3*w.k) = 16^w.v := by rw [Y,← pow_add,w.scale_eq]

theorem rows_small : (rows w.B).card * 32 ≤ w.Y := by
  rw [rows,card_range,Y,show 16 = (2:ℕ)^4 by decide,← pow_mul]
  have he : 2 * 2^w.B * 32 = (2:ℕ)^(w.B+6) := by rw [pow_add];ring
  rw [he]
  apply Nat.pow_le_pow_right (by decide)
  have := w.base_long
  have := w.le_v
  have := w.scale_eq
  have := w.late
  omega

theorem label_small {D : ℕ} (hd : D+4 ≤ w.k) :
    2 * D * (16^(w.k+1))^2 * w.Y ≤ 16^w.v := by
  have he : 2 * D ≤ 16^(D+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by decide) (Sparse.nat_le_pow16 _)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)).trans ?_
  rw [Y,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := w.scale_eq
  omega

end Window

end PrimitiveGrowth.Blocks

end
