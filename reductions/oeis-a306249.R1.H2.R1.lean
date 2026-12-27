import OMAReductions.R_oeis_a306249_R1
import Mathlib

/-!
# A sign-moment criterion for nonnegative representations
Source: https://oeis.org/A306249. Statement by @JeremyDevs.
Credit: @Zihanbubu. For the distinction between integer and
nonnegative representations see https://doi.org/10.1016/j.jnt.2016.07.024.

For an integer representation in the box let b count the negative
coordinates among x,y,z. The first test only needs the first and second
moments of b. The other tests the parity bias. Neither isolates a single
orthant. The certificate is the identity

  10 b^2 + 33 + 10 [b even] - 40 b - 3 = 40 [b = 0]   (b = 0,1,2,3).

The constants were chosen after finite experiments. Both distribution
inequalities are conjectural.
-/

namespace OMA.R_oeis_a306249_R1_H2_R1
open Filter Finset OMA.S_oeis_a306249
open scoped Topology

def H1 : Prop :=
  let S := fun n : ℕ =>
    let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
    (I ×ˢ (I ×ˢ (I ×ˢ range 2))).filter fun p : ℤ × ℤ × ℤ × ℕ =>
      p.1*(2*p.1-1) + p.2.1*(3*p.2.1-1) + p.2.2.1*(4*p.2.2.1-1) + 4*(p.2.2.2 : ℤ) = (n : ℤ)
  let b := fun p : ℤ × ℤ × ℤ × ℕ =>
    (if p.1 < 0 then 1 else 0 : ℕ) + (if p.2.1 < 0 then 1 else 0) +
      (if p.2.2.1 < 0 then 1 else 0)
  ∀ n : ℕ, 10000 < n →
    (∑ p ∈ S n, 40*b p) ≤ ∑ p ∈ S n, (10*(b p)^2 + 33)

def H2 : Prop :=
  let S := fun n : ℕ =>
    let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
    (I ×ˢ (I ×ˢ (I ×ˢ range 2))).filter fun p : ℤ × ℤ × ℤ × ℕ =>
      p.1*(2*p.1-1) + p.2.1*(3*p.2.1-1) + p.2.2.1*(4*p.2.2.1-1) + 4*(p.2.2.2 : ℤ) = (n : ℤ)
  let b := fun p : ℤ × ℤ × ℤ × ℕ =>
    (if p.1 < 0 then 1 else 0 : ℕ) + (if p.2.1 < 0 then 1 else 0) +
      (if p.2.2.1 < 0 then 1 else 0)
  ∀ n : ℕ, 10000 < n →
    3 * (S n).card < ∑ p ∈ S n, (if b p % 2 = 0 then 10 else 0 : ℕ)

lemma find_chamber (s : Finset (ℤ × ℤ × ℤ × ℕ)) (b : ℤ × ℤ × ℤ × ℕ → ℕ)
    (bound : ∀ p, b p ≤ 3)
    (h : (∑ p ∈ s, 40*b p) ≤ ∑ p ∈ s, (10*(b p)^2 + 33))
    (e : 3*s.card < ∑ p ∈ s, (if b p % 2 = 0 then 10 else 0 : ℕ)) :
    ∃ p ∈ s, b p = 0 := by
  by_contra! no
  have eq : (∑ p ∈ s, ((10*(b p)^2 + 33) + (if b p % 2 = 0 then 10 else 0 : ℕ))) =
      ∑ p ∈ s, (40*b p + 3) := by
    apply sum_congr rfl
    intro p hp
    have a := no p hp
    have u := bound p
    have : b p = 1 ∨ b p = 2 ∨ b p = 3 := by omega
    rcases this with v|v|v <;> rw [v] <;> decide
  rw [sum_add_distrib, sum_add_distrib (f := fun p => 40*b p) (g := fun _ => 3),
    sum_const, smul_eq_mul, Nat.mul_comm _ 3] at eq
  omega

lemma countHit {n x y z w : ℕ} (h : P n x y z w) : 0 < a n := by
  let B := Set.Iic n
  have sub : {p : ℕ × ℕ × ℕ × ℕ | P n p.1 p.2.1 p.2.2.1 p.2.2.2} ⊆
      B ×ˢ (B ×ˢ (B ×ˢ B)) := by
    rintro ⟨u,v,r,s⟩ hp
    have e : u*(2*u-1) + v*(3*v-1) + r*(4*r-1) + s*(5*s-1) = n := hp.2
    have small (j k : ℕ) (hk : 2 ≤ k) : j ≤ j*(k*j-1) := by
      by_cases hj : j = 0
      · simp [hj]
      exact Nat.le_mul_of_pos_right _ (by have := Nat.mul_le_mul_right j hk; omega)
    have h1 := small u 2 le_rfl
    have h2 := small v 3 (by decide)
    have h3 := small r 4 (by decide)
    have h4 := small s 5 (by decide)
    exact ⟨show u ≤ n by omega, show v ≤ n by omega, show r ≤ n by omega,
      show s ≤ n by omega⟩
  have f := Set.finite_Iic n
  exact (Set.ncard_pos ((f.prod (f.prod (f.prod f))).subset sub)).mpr ⟨(x,y,z,w),h⟩

lemma toInt (k i : ℕ) (hk : 0 < k) :
    (↑(i*(k*i-1) : ℕ) : ℤ) = (i : ℤ)*(k*i-1) := by
  by_cases hi : i = 0
  · simp [hi]
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k*i from Nat.mul_pos hk (by omega))]
  simp

theorem main : H1 → H2 → OMA.R_oeis_a306249_R1.H2 := by
  intro h e n hn
  let S := fun n : ℕ =>
    let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
    (I ×ˢ (I ×ˢ (I ×ˢ range 2))).filter fun p : ℤ × ℤ × ℤ × ℕ =>
      p.1*(2*p.1-1) + p.2.1*(3*p.2.1-1) + p.2.2.1*(4*p.2.2.1-1) + 4*(p.2.2.2 : ℤ) = (n : ℤ)
  let b := fun p : ℤ × ℤ × ℤ × ℕ =>
    (if p.1 < 0 then 1 else 0 : ℕ) + (if p.2.1 < 0 then 1 else 0) +
      (if p.2.2.1 < 0 then 1 else 0)
  have bound (p : ℤ × ℤ × ℤ × ℕ) : b p ≤ 3 := by
    dsimp only [b]
    split_ifs <;> omega
  obtain ⟨⟨x,y,z,w⟩,hm,hb⟩ := find_chamber (S n) b bound (h n hn) (e n hn)
  obtain ⟨box,he⟩ := mem_filter.mp hm
  have hw : w < 2 := mem_range.mp (mem_product.mp (mem_product.mp (mem_product.mp box).2).2).2
  have pos : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
    dsimp [b] at hb
    split_ifs at hb <;> omega
  change x*(2*x-1) + y*(3*y-1) + z*(4*z-1) + 4*(w : ℤ) = (n : ℤ) at he
  apply countHit (x := x.toNat) (y := y.toNat) (z := z.toNat) (w := w)
  refine ⟨by omega, ?_⟩
  suffices eq : (↑(x.toNat*(2*x.toNat-1) + y.toNat*(3*y.toNat-1) +
      z.toNat*(4*z.toNat-1) + w*(5*w-1) : ℕ) : ℤ) = (n : ℤ) by
    exact Int.ofNat_injective eq
  simp only [Nat.cast_add, toInt _ _ (by decide : 0 < 2), toInt _ _ (by decide : 0 < 3),
    toInt _ _ (by decide : 0 < 4), toInt _ _ (by decide : 0 < 5),
    Int.toNat_of_nonneg pos.1, Int.toNat_of_nonneg pos.2.1, Int.toNat_of_nonneg pos.2.2,
    Nat.cast_ofNat]
  interval_cases w <;> norm_num at he ⊢ <;> exact he

end OMA.R_oeis_a306249_R1_H2_R1
