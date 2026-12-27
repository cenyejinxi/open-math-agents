import OMAReductions.R_arxiv_2603_29973_R1_H3_R1
import Mathlib

section

open OMA.S_arxiv_2603_29973 MeasureTheory
open scoped Polynomial

private lemma aux_exp (m : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * x)) =
    if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  rw [integral_exp_mul_complex]
  · simp [show Complex.exp (2 * Real.pi * Complex.I * m) = 1 from
      Complex.exp_eq_one_iff.2 ⟨m, by ring⟩]
  · simp [hm, Real.pi_ne_zero]

private lemma aux_itc (n : ℕ) (b c : ℤ) (r : ℂ)
    (hr : r ^ 2 = (c : ℂ)) (hr0 : r ≠ 0) :
    (∫ x in (0 : ℝ)..1, (b + 2 * r * Real.cos (2 * Real.pi * x)) ^ n) =
    (trinomial n b c : ℂ) := by
  let P : ℤ[X] := (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) ^ n
  have hpoint : ∀ x : ℝ,
      ((b : ℂ) + 2 * r * (Real.cos (2 * Real.pi * x) : ℂ)) ^ n =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        (P.coeff m * r ^ ((m : ℤ) - n)) *
          Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * x) := by
    intro x
    let z := Complex.exp (2 * Real.pi * Complex.I * x)
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hcos : 2 * (Real.cos (2 * Real.pi * x) : ℂ) = z + z⁻¹ := by
      simp only [z, Complex.ofReal_cos, Complex.two_cos, ← Complex.exp_neg]
      push_cast; ring_nf
    have hbase : (b : ℂ) + 2 * r * (Real.cos (2 * Real.pi * x) : ℂ) =
        (r * z)⁻¹ * ((r * z) ^ 2 + (b : ℂ) * (r * z) + (c : ℂ)) := by
      have h1 : 2 * r * (Real.cos (2 * Real.pi * x) : ℂ) = r * (z + z⁻¹) := by
        rw [← hcos]; ring
      rw [h1, ← hr]
      field_simp [hr0, hz0]
      ring
    have heval : ((r * z) ^ 2 + (b : ℂ) * (r * z) + (c : ℂ)) ^ n =
        Polynomial.eval₂ (Int.castRingHom ℂ) (r * z) P := by
      dsimp only [P]
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]
    rw [hbase, mul_pow, heval, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpow : (r * z)⁻¹ ^ n * (r * z) ^ m =
        r ^ ((m : ℤ) - n) * Complex.exp (2 * Real.pi * Complex.I * ((m - n : ℤ) : ℂ) * x) := by
      have hrz0 : r * z ≠ 0 := mul_ne_zero hr0 hz0
      rw [inv_pow, ← zpow_natCast (r * z) n, ← zpow_neg, ← zpow_natCast (r * z) m,
          ← zpow_add₀ hrz0, show -(n : ℤ) + (m : ℤ) = (m : ℤ) - n by ring, mul_zpow]
      congr 1
      dsimp only [z]
      rw [← Complex.exp_int_mul]
      congr 1; push_cast; ring
    simp only [Int.coe_castRingHom]
    linear_combination (P.coeff m : ℂ) * hpow
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, aux_exp]
    rw [Finset.sum_eq_single n]
    · simp only [sub_self, zpow_zero, mul_one, ↓reduceIte]
      rfl
    · exact fun m _ hmn => by simp [sub_eq_zero, hmn]
    · intro h
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega : P.natDegree < n)]
  · exact fun m _ => Continuous.intervalIntegrable (by fun_prop) 0 1

private lemma aux_tri (k : ℕ) : trinomial k 2 1 = (2 * k).choose k := by
  rw [trinomial, show (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1 : ℤ[X]) =
    (Polynomial.X + 1) ^ 2 by simp only [map_one, map_ofNat]; ring, ← pow_mul,
    Polynomial.coeff_X_add_one_pow]

private lemma aux_geom {𝕜 : Type*} [NormedField 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (16 * (k : 𝕜) + 3) * z ^ k) ((3 + 13 * z) / (1 - z) ^ 2) := by
  have := sub_ne_zero.2 fun h : (1 : 𝕜) = z => by simp [← h] at hz
  rw [show (3 + 13 * z) / (1 - z) ^ 2 = 16 * (z / (1 - z) ^ 2) + 3 * (1 - z)⁻¹ by field_simp; ring]
  exact (((hasSum_coe_mul_geometric_of_norm_lt_one hz).mul_left 16).add
    ((hasSum_geometric_of_norm_lt_one hz).mul_left 3)).congr_fun fun k => by ring

private lemma aux_lvl {G : ℝ → ℝ} {B : ℕ → ℝ} {g : ℕ → ℝ → ℂ}
    (hp : ∀ x, HasSum (fun k => (g k x).re) (G x)) (hc : ∀ k, Continuous (g k))
    (hb : ∀ k x, ‖(g k x).re‖ ≤ B k) (hs : Summable B) :
    HasSum (fun k => (∫ x in (0 : ℝ)..1, g k x).re) (∫ x in (0 : ℝ)..1, G x) ∧
      ∀ k, ‖(∫ x in (0 : ℝ)..1, g k x).re‖ ≤ B k := by
  have e (k) : (∫ x in (0 : ℝ)..1, g k x).re = ∫ x in (0 : ℝ)..1, (g k x).re :=
    (Complex.reCLM.intervalIntegral_comp_comm ((hc k).intervalIntegrable 0 1)).symm
  simp only [e]
  exact ⟨intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => B k)
    (fun k => (Complex.continuous_re.comp (hc k)).aestronglyMeasurable)
    (fun k => ae_of_all _ fun x _ => hb k x) (ae_of_all _ fun _ _ => hs) intervalIntegrable_const
    (ae_of_all _ fun x _ => hp x), fun k => by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun x _ => hb k x⟩

theorem OMA.solution : OMA.R_arxiv_2603_29973_R1_H3_R1.H1 := by
  unfold OMA.R_arxiv_2603_29973_R1_H3_R1.H1
  intro w
  have hw : ∀ s t v, ‖w s t v‖ ≤ 4 * 28 * 14 ^ 2 / 40804 := fun s t v => by
    have : √20 ≤ 9 / 2 := Real.sqrt_le_iff.2 (by norm_num)
    have : √5 ≤ 5 / 2 := Real.sqrt_le_iff.2 (by norm_num)
    simp only [w, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_ofNat]
    gcongr <;> refine (norm_add_le _ _).trans ?_ <;> simp [-Complex.ofReal_cos, abs_of_nonneg] <;>
      nlinarith [Real.abs_cos_le_one (2 * Real.pi * s), Real.abs_cos_le_one (2 * Real.pi * t),
        Real.abs_cos_le_one (2 * Real.pi * v), abs_nonneg (Real.cos (2 * Real.pi * t)),
        abs_nonneg (Real.cos (2 * Real.pi * v))]
  have hB := (aux_geom (show ‖(4 * 28 * 14 ^ 2 / 40804 : ℝ)‖ < 1 by norm_num)).summable
  have h1 (s t : ℝ) := aux_lvl (fun v => Complex.hasSum_re (aux_geom ((hw s t v).trans_lt (by norm_num))))
    (fun k => by fun_prop) (fun k v => (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_pow]; gcongr; exacts [(norm_add_le _ _).trans (by simp), hw s t v])) hB
  have h2 (s : ℝ) := aux_lvl (fun t => (h1 s t).1) (fun k => by fun_prop) (fun k t => (h1 s t).2 k) hB
  have h3 := aux_lvl (fun s => (h2 s).1) (fun k => by fun_prop) (fun k s => (h2 s).2 k) hB
  refine (h3.1.congr_fun fun k => ?_).tsum_eq
  have e1 := aux_itc k 2 1 1 (by norm_num) one_ne_zero
  have e2 := aux_itc k 19 (-20) (Complex.I * √20) (by simp [mul_pow, ← Complex.ofReal_pow]) (by norm_num)
  have e3 := aux_itc (2 * k) 9 (-5) (Complex.I * √5) (by simp [mul_pow, ← Complex.ofReal_pow]) (by norm_num)
  simp only [Int.cast_ofNat, mul_one, mul_assoc] at e1 e2 e3
  simp only [w, div_pow, mul_pow, ← pow_mul, mul_assoc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div, e1, e2, e3, aux_tri]
  rw [← Complex.ofReal_re (term ..)]
  congr 1
  push_cast [term]
  ring

end
