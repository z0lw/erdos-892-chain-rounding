module

public import Erdos892.SparseProduct
import Mathlib.Tactic.Positivity

/-!
# Packing countably many copies at sparse costs

For each positive index i in I the code sends n to a number of size
at most K i n. A divisibility comparison of two outputs forces equal
indices and the same comparison of the two inputs. No primitivity or
coprimality hypothesis on the indices is needed.
-/

@[expose] public section

open Finset

namespace PrimitiveGrowth.Sparse

variable {P : ℕ → Finset ℕ} {I : Set ℕ} {C : ℝ}

def Free (P : ℕ → Finset ℕ) (r : ℕ) : Prop :=
  0 < r ∧ ∀ k, ∀ p ∈ P k, ¬p ∣ r

theorem split_off (hp : Reserve P) (n : ℕ) (hn : 0 < n) :
    ∃ m r : ℕ, Supported P m ∧ Free P r ∧ m*r = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : ∃ k, ∃ p ∈ P k, p ∣ n
    · obtain ⟨k,p,hp',hd⟩ := he
      have hpr := (hp.window k p hp').2.1
      have hq : 0 < n / p := Nat.pos_of_mul_pos_left (by rw [Nat.mul_div_cancel' hd];exact hn)
      obtain ⟨m,r,hm,hr,heq⟩ := ih (n/p) (Nat.div_lt_self hn hpr.one_lt) hq
      refine ⟨p*m,r,⟨Nat.mul_pos hpr.pos hm.1,?_⟩,hr,?_⟩
      · intro q hprime hdvd
        rcases hprime.dvd_mul.mp hdvd with hq | hq
        · have hqp : q = p := ((hpr.dvd_iff_eq hprime.ne_one).mp hq).symm
          exact ⟨k,hqp.symm ▸ hp'⟩
        · exact hm.2 q hprime hq
      · rw [Nat.mul_assoc,heq,Nat.mul_div_cancel' hd]
    · refine ⟨1,n,⟨by decide,?_⟩,⟨hn,fun k p hpd hd => he ⟨k,p,hpd,hd⟩⟩,one_mul _⟩
      exact fun p hpr hd => (hpr.ne_one (Nat.eq_one_of_dvd_one hd)).elim

/-- A code with linear cost in each index and in each input value. -/
structure Code (I : Set ℕ) (K : ℕ) (F : ℕ → ℕ → ℕ) : Prop where
  pos : 0 < K
  bound : ∀ i ∈ I, 0 < i → ∀ n, 0 < n → 0 < F i n ∧ F i n ≤ K * i * n
  preserve : ∀ i ∈ I, 0 < i → ∀ n, 0 < n → ¬2 ∣ n → 2 < F i n ∧ ¬2 ∣ F i n
  reflect : ∀ i ∈ I, 0 < i → ∀ j ∈ I, 0 < j →
    ∀ m n, 0 < m → 0 < n → F i m ∣ F j n → i = j ∧ m ∣ n

theorem code_for (hi : Budget I C) :
    ∃ (K : ℕ) (F : ℕ → ℕ → ℕ), Code I K F := by
  obtain ⟨P,hp⟩ := reserve_exists
  obtain ⟨K,q,hk,hs,hq⟩ := assignment hp hi
  have hf : ∀ n : ℕ, ∃ m r : ℕ, 0 < n → Supported P m ∧ Free P r ∧ m*r = n := by
    intro n
    by_cases hn : 0 < n
    · obtain ⟨m,r,h⟩ := split_off hp n hn
      exact ⟨m,r,fun _ => h⟩
    · exact ⟨1,1,fun h => (hn h).elim⟩
  choose m r f using hf
  let F (i n : ℕ) := q i (m n) * r n
  refine ⟨K,F,hk,?_,?_,?_⟩
  · intro i hI hip n hn
    obtain ⟨hm,hr,he⟩ := f n hn
    obtain ⟨⟨k,hp'⟩,hu⟩ := hs i hI hip _ hm
    have hpos := (hp.window _ _ hp').2.1.pos
    refine ⟨Nat.mul_pos hpos hr.1,(Nat.mul_le_mul_right _ hu).trans_eq ?_⟩
    rw [← Nat.mul_assoc K i, Nat.mul_assoc,he]
  · intro i hI hip n hn ho
    obtain ⟨hm,hr,he⟩ := f n hn
    obtain ⟨⟨k,hp'⟩,_⟩ := hs i hI hip _ hm
    obtain ⟨hk0,hpr,hl,_⟩ := hp.window k _ hp'
    have hq' : 2 < q i (m n) := lt_trans
      ((by decide : 2 < 16^1).trans_le (Nat.pow_le_pow_right (by decide) hk0)) hl
    have he' : ¬ 2 ∣ q i (m n) := fun hd =>
      hq'.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hd)
    refine ⟨hq'.trans_le (Nat.le_mul_of_pos_right _ hr.1),fun hd => ho ?_⟩
    rw [← he]
    exact dvd_mul_of_dvd_right ((Nat.prime_two.dvd_mul.mp hd).resolve_left he') _
  · intro i hI hip j hJ hjp a b ha hb hd
    obtain ⟨hma,hra,hea⟩ := f a ha
    obtain ⟨hmb,hrb,heb⟩ := f b hb
    obtain ⟨k,hp'⟩ := (hs i hI hip _ hma).1
    obtain ⟨l,hp''⟩ := (hs j hJ hjp _ hmb).1
    have hpr := (hp.window k _ hp').2.1
    have hpr' := (hp.window l _ hp'').2.1
    have hdiv : q i (m a) ∣ q j (m b) * r b := (dvd_mul_right _ _).trans hd
    have he := ((hpr'.dvd_iff_eq hpr.ne_one).mp
      ((hpr.dvd_mul.mp hdiv).resolve_right (hrb.2 k _ hp'))).symm
    have hpair := hq i hI hip _ hma j hJ hjp _ hmb he
    refine ⟨hpair.1,?_⟩
    unfold F at hd
    rw [he] at hd
    have hu := Nat.mul_dvd_mul_left (m a) ((Nat.mul_dvd_mul_iff_left hpr'.pos).mp hd)
    rw [hea,hpair.2,heb] at hu
    exact hu

theorem Code.injective {K : ℕ} {F : ℕ → ℕ → ℕ} (h : Code I K F)
    {i j m n : ℕ} (hi : i ∈ I) (hip : 0 < i) (hj : j ∈ I) (hjp : 0 < j)
    (hm : 0 < m) (hn : 0 < n) (he : F i m = F j n) : i = j ∧ m = n := by
  have hab := h.reflect i hi hip j hj hjp m n hm hn (dvd_of_eq he)
  have hba := h.reflect j hj hjp i hi hip n m hn hm (dvd_of_eq he.symm)
  exact ⟨hab.1,Nat.dvd_antisymm hab.2 hba.2⟩

variable {K : ℕ} {F : ℕ → ℕ → ℕ} {A : ℕ → Set ℕ}

def combined (I : Set ℕ) (F : ℕ → ℕ → ℕ) (A : ℕ → Set ℕ) : Set ℕ :=
  {z | ∃ i ∈ I, 0 < i ∧ ∃ n ∈ A i, F i n = z}

theorem Code.primitive (h : Code I K F) (ha : ∀ i ∈ I, 0 < i → Primitive (A i)) :
    Primitive (combined I F A) := by
  constructor
  · rintro _ ⟨i,hi,hip,n,hn,rfl⟩
    exact (h.bound i hi hip n ((ha i hi hip).1 n hn)).1
  · rintro _ ⟨i,hi,hip,m,hm,rfl⟩ _ ⟨j,hj,hjp,n,hn,rfl⟩ hd
    obtain ⟨rfl,hdiv⟩ := h.reflect i hi hip j hj hjp m n
      ((ha i hi hip).1 m hm) ((ha j hj hjp).1 n hn) hd
    rw [(ha i hi hip).2 m hm n hn hdiv]

theorem Code.count_le (h : Code I K F) (A : ℕ → Set ℕ) (X Y : ℕ)
    (u : ℕ → ℕ) (fit : ∀ i, 0 < i → K * i * u i ≤ Y) :
    ∑ i ∈ trunc I X, (trunc (A i) (u i)).card ≤ (trunc (combined I F A) Y).card := by
  let T (i : ℕ) := trunc (A i) (u i)
  let g : (Σ _i : ℕ, ℕ) → ℕ := fun z => F z.1 z.2
  rw [← card_sigma (trunc I X) T]
  apply card_le_card_of_injOn g
  · rintro ⟨i,m⟩ hv
    obtain ⟨hi,hm⟩ := mem_sigma.mp hv
    obtain ⟨⟨hip,_⟩,hi'⟩ := mem_trunc.mp hi
    obtain ⟨⟨hmp,hmu⟩,hm'⟩ := mem_trunc.mp hm
    obtain ⟨hl,hu⟩ := h.bound i hi' hip m hmp
    exact mem_trunc.mpr ⟨⟨hl,hu.trans ((Nat.mul_le_mul_left _ hmu).trans (fit i hip))⟩,
      i,hi',hip,m,hm',rfl⟩
  · rintro ⟨i,m⟩ hu ⟨j,n⟩ hv he
    obtain ⟨hi,hm⟩ := mem_sigma.mp hu
    obtain ⟨hj,hn⟩ := mem_sigma.mp hv
    obtain ⟨⟨hip,_⟩,hi'⟩ := mem_trunc.mp hi
    obtain ⟨⟨hjp,_⟩,hj'⟩ := mem_trunc.mp hj
    have he' : F i m = F j n := he
    obtain ⟨rfl,rfl⟩ := h.injective hi' hip hj' hjp
      (mem_trunc.mp hm).1.1 (mem_trunc.mp hn).1.1 he'
    rfl

theorem Code.count (h : Code I K F) (A : ℕ → Set ℕ) (X D : ℕ) :
    ∑ i ∈ trunc I X, (trunc (A i) (D * (X/i))).card ≤
      (trunc (combined I F A) (K * D * X)).card := by
  refine h.count_le A X _ (fun i => D * (X/i)) (fun i _ => ?_)
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le X i)

/-- Countably many prescribed copies. One constant works for every
choice of primitive sets, every multiplier and every cutoff. -/
theorem pack (hi : Budget I C) :
    ∃ K : ℕ, 0 < K ∧ ∀ A : ℕ → Set ℕ, (∀ i ∈ I, 0 < i → Primitive (A i)) →
      ∃ B : Set ℕ, Primitive B ∧ ∀ X D : ℕ,
        ∑ i ∈ trunc I X, (trunc (A i) (D * (X/i))).card ≤ (trunc B (K * D * X)).card := by
  obtain ⟨k,f,h⟩ := code_for hi
  exact ⟨k,h.pos,fun a ha => ⟨combined I f a,h.primitive ha,h.count a⟩⟩

end PrimitiveGrowth.Sparse

end
