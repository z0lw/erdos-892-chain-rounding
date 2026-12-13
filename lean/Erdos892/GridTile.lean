module

public import Erdos892.ProfileBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One exact refinement of the threshold grid

Avoid a wraparound by testing nonnegative functions which vanish near
the upper end. Each required fine point has K explicit preimages.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Blocks

open Sparse

open scoped BigOperators

def tile (M : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  ((p.2+1)*M - (p.1%M) - 1, p.1/M+(p.2+1))

variable {M Q T K R : ℕ}

theorem tile_eq (hM : 0 < M) (p : ℕ × ℕ) :
    (tile M p).2 * M = p.1 + ((tile M p).1+1) := by
  have he := Nat.div_add_mod' p.1 M
  have hm := Nat.mod_lt p.1 hM
  have hk : M ≤ (p.2+1)*M := Nat.le_mul_of_pos_left M (Nat.succ_pos p.2)
  unfold tile
  dsimp only
  rw [Nat.add_mul]
  omega

theorem tile_inj (hM : 0 < M) : Function.Injective (tile M) := by
  intro p q he
  have h := tile_eq hM p
  rw [he,tile_eq hM] at h
  have hn := Nat.add_right_cancel h
  have hj := congrArg Prod.snd he
  change p.1/M+(p.2+1) = q.1/M+(q.2+1) at hj
  rw [← hn] at hj
  exact Prod.ext hn.symm (Nat.succ.inj (Nat.add_left_cancel hj))

theorem tile_mem (hM : 0 < M) (ht : Q*M = T) (hr : K*M = R) {p : ℕ × ℕ}
    (hp : p ∈ range (2*T-R) ×ˢ range K) :
    tile M p ∈ range R ×ˢ range (2*Q) := by
  obtain ⟨hn,hk⟩ := mem_product.mp hp
  rw [mem_range] at hn hk
  have hi : (tile M p).1 < R := by
    have hm : (p.2+1)*M ≤ R := (Nat.mul_le_mul_right M hk).trans_eq hr
    have hv := Nat.mod_lt p.1 hM
    have hpos : M ≤ (p.2+1)*M := Nat.le_mul_of_pos_left M (Nat.succ_pos p.2)
    change (p.2+1)*M - (p.1%M) - 1 < R
    omega
  refine mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr (Nat.lt_of_mul_lt_mul_right (a := M) ?_)⟩
  rw [tile_eq hM,mul_assoc,ht]
  omega

theorem tile_point (hM : 0 < M) (hQ : 0 < Q) (ht : Q*M = T) (p : ℕ × ℕ) :
    ((tile M p).2:ℝ)/Q - (((tile M p).1:ℝ)+1)/T = (p.1:ℝ)/T := by
  have he : ((tile M p).2:ℝ) * M = p.1 + (((tile M p).1:ℝ)+1) := by
    exact_mod_cast tile_eq hM p
  rw [← ht,Nat.cast_mul]
  field_simp
  linarith

noncomputable def grid (Q : ℕ) (g : ℝ → ℝ) : ℝ :=
  𝔼 j ∈ range (2*Q), g ((j:ℝ)/Q)

theorem refine_grid (hM : 0 < M) (hQ : 0 < Q) (hK : 0 < K)
    (ht : Q*M = T) (hr : K*M = R) (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hz : ∀ x : ℝ, 2 - (R:ℝ)/T ≤ x → g x = 0) :
    grid T g ≤ 𝔼 i ∈ range R, grid Q (fun x => g (x-((i:ℝ)+1)/T)) := by
  let F (p : ℕ × ℕ) := g ((p.1:ℝ)/T)
  let G (p : ℕ × ℕ) := g ((p.2:ℝ)/Q - ((p.1:ℝ)+1)/T)
  have b : ∑ p ∈ range (2*T-R) ×ˢ range K, F p ≤ ∑ p ∈ range R ×ˢ range (2*Q), G p := by
    apply sum_le_sum_of_injOn (tile M) (tile_inj hM).injOn
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      exact tile_mem hM ht hr hp
    · intro p _
      exact le_of_eq (congrArg g (tile_point hM hQ ht p).symm)
    · exact fun _ _ _ => hg _
  have hT : 0 < T := ht ▸ Nat.mul_pos hQ hM
  have hR : 0 < R := hr ▸ Nat.mul_pos hK hM
  have he : ∑ n ∈ range (2*T-R), g ((n:ℝ)/T) =
      ∑ n ∈ range (2*T), g ((n:ℝ)/T) := by
    refine sum_subset (range_mono (Nat.sub_le _ _)) ?_
    intro n _ hn
    apply hz
    have h : (2:ℝ)*T ≤ (n:ℝ)+R := by
      exact_mod_cast (show 2*T ≤ n+R by rw [mem_range] at hn;omega)
    field_simp
    linarith
  rw [sum_product] at b
  simp only [F,sum_const,card_range,nsmul_eq_mul,← mul_sum,he] at b
  unfold grid
  rw [← expect_product',expect_eq_sum_div_card,expect_eq_sum_div_card,card_product,
    card_range,card_range,card_range,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  change (∑ n ∈ range (2*T), g ((n:ℝ)/T)) / (2*T) ≤
    (∑ p ∈ range R ×ˢ range (2*Q), G p) / ((R:ℝ) * (2*Q))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (R:ℝ) * (2*Q) = (K:ℝ) * (2*T) := by rw [← hr,← ht];push_cast;ring
  rw [hc,← mul_assoc,mul_comm _ (K:ℝ)]
  exact mul_le_mul_of_nonneg_right b (by positivity)

end PrimitiveGrowth.Blocks

end
