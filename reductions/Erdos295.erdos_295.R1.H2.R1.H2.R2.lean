import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

-- Reduction Erdos295.erdos_295.R1.H2.R1.H2.R2 of step Erdos295.erdos_295.R1.H2.R1.H2
-- Credit: @sbkoth

/-
# Exponential denominator bound for nearly consecutive Egyptian fractions

Under the hypotheses of `Erdos295.erdos_295.R1.H2.R1.H2`, for every fixed `A : ℕ`
and all sufficiently large `N`:

1. `q ≥ B + 1` and `z ≥ B + 2` automatically (since `a` gives `m` distinct
   integers in `[N, q - 1]`).
2. Comparing the harmonic sum to `log` gives `5 * N ≤ 2 * B` and `5 * B ≤ 14 * N`
   (i.e. `2.5 N ≤ B ≤ 2.8 N`), and hence `t ^ 2 ≤ 18 * A * N`.
3. The harmonic exchange inequality gives
   `∑ h ∈ H, (1/h - 1/B) + ∑ x ∈ O, (1/B - 1/x) ≤ A/N`, so at most `18 * A`
   outliers exceed `6 * B / 5`.
4. Every prime `p ∈ (N, ⌊5N/2⌋]` divides either a hole in `H` or an outlier in
   `O ∪ {q, z}` (since `B < 3p`, so `{p}` and `{p, 2p}` cannot cancel `p` for
   `p > 3`).
5. Applying Mathlib's elementary Chebyshev bounds `θ(⌊5N/2⌋) - θ(N) ≥ N/4` for
   large `N` yields the exponential tail bound `2 ^ N ≤ z ^ (150 * (A + 1))`.

We then split the residual by whether `q ≤ 2 * B` (`H1`: `q` is linear, `z`
alone carries the exponential bound) or `2 * B < q` (`H2`: both `q` and `z`
exceed `2 * B`).
-/

namespace OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2

open Filter Finset Chebyshev

private lemma strictMono_add_le {m N : ℕ} {a : Fin m → ℕ}
    (ha : StrictMono a) (hN : ∀ i, N ≤ a i) (i : Fin m) :
    N + i.val ≤ a i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simpa using hN ⟨0, hk⟩
  | succ k ih =>
    have h1 : N + k ≤ a ⟨k, by omega⟩ := ih (by omega)
    have h2 : a ⟨k, by omega⟩ < a ⟨k + 1, hk⟩ := ha (by simp [Fin.lt_def])
    dsimp only; omega

private lemma log_div_le_inv (n : ℕ) (hn : 0 < n) :
    Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
  have heq : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 = 1 / (n : ℝ) := by
    push_cast; field_simp; ring
  linarith

private lemma inv_le_log_div (n : ℕ) (hn : 2 ≤ n) :
    1 / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := by positivity
  have hm' : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (n : ℝ) / ((n - 1 : ℕ) : ℝ) by positivity)
  have heq : 1 - ((n : ℝ) / ((n - 1 : ℕ) : ℝ))⁻¹ = 1 / (n : ℝ) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show (n - 1 : ℕ) + 1 = n by omega)
      linarith
    rw [hsub]; field_simp; ring
  linarith

private lemma sum_log_telescope (N k : ℕ) (hN : 0 < N) :
    ∑ i : Fin k, Real.log (((N + i.val + 1 : ℕ) : ℝ) / ((N + i.val : ℕ) : ℝ)) =
      Real.log (((N + k : ℕ) : ℝ) / (N : ℝ)) := by
  induction k with
  | zero =>
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    simp [div_self hN0]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hp1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) / (N : ℝ) := by positivity
    have hp2 : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) / ((N + k : ℕ) : ℝ) := by positivity
    rw [← Real.log_mul hp1.ne' hp2.ne']
    congr 1
    have hNk : ((N + k : ℕ) : ℝ) ≠ 0 := by positivity
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hss0 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs0
  have hlog : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos hss0
  have h1 : Real.log (Real.sqrt (Real.sqrt x)) = Real.log (Real.sqrt x) / 2 :=
    Real.log_sqrt hs0.le
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 :=
    Real.log_sqrt hx0
  linarith

set_option maxHeartbeats 800000 in
private lemma exp_tail_bound {A N m : ℕ} {a : Fin m → ℕ} {q z : ℕ}
    (hN_large : max 1000000000000 (40000000000 * A * A + 40 * A) ≤ N)
    (ha : StrictMono a) (hlo : ∀ i, N ≤ a i)
    (hscaled : (N : ℚ) * ((∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) - 1) ≤ A)
    (htbound : N * (Finset.univ.filter fun i => N + m - 1 < a i).card ^ 2 ≤
      A * ((N + m - 1) * ((N + m - 1) + (Finset.univ.filter fun i => N + m - 1 < a i).card)))
    (hNq : N ≤ q) (hq : ∀ i, a i < q) (hqz : q < z)
    (hEq : 1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ)) :
    let B := N + m - 1
    let t := (Finset.univ.filter fun i => B < a i).card
    B < q ∧ 5 * N ≤ 2 * B ∧ 5 * B ≤ 14 * N ∧ t ^ 2 ≤ 18 * A * N ∧
      2 ^ N ≤ z ^ (150 * (A + 1)) := by
  intro B t
  have hN40 : 40 ≤ N := by
    have := le_trans (le_max_left 1000000000000 (40000000000 * A * A + 40 * A)) hN_large
    omega
  have hNA : 40 * A ≤ N := by
    have h1 := le_trans (le_max_right 1000000000000 (40000000000 * A * A + 40 * A)) hN_large
    omega
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  -- Step 1: m ≥ 1 and q ≥ N + m, z ≥ N + m + 1
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hEq
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
    have hz_pos : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (show 0 < z by omega)
    have h1 : 1 / (q : ℚ) ≤ 1 / (N : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hNpos) (by exact_mod_cast hNq)
    have h2 : 1 / (z : ℚ) ≤ 1 / (N : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hNpos) (by exact_mod_cast (show N ≤ z by omega))
    have h3 : (2 : ℚ) / (N : ℚ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hNpos)]
      exact_mod_cast (show 2 < N by omega)
    have h4 : 1 / (N : ℚ) + 1 / (N : ℚ) = (2 : ℚ) / (N : ℚ) := by ring
    linarith
  have hq_ge : N + m ≤ q := by
    have h := strictMono_add_le ha hlo ⟨m - 1, by omega⟩
    dsimp only at h
    have hlt := hq ⟨m - 1, by omega⟩
    omega
  have hB_lt_q : B < q := by omega
  have hz_ge : N + m + 1 ≤ z := by omega
  have hB_eq : B + 1 = N + m := by omega
  -- Step 2: Upper bound 5 * B ≤ 14 * N
  have hH_upper : (∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℝ)) ≤ 1 + (A : ℝ) / (N : ℝ) := by
    have hq1 : (∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) ≤ 1 + (A : ℚ) / (N : ℚ) := by
      have hNp : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos
      have : (∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) - 1 ≤ (A : ℚ) / (N : ℚ) := by
        rw [le_div_iff₀ hNp]; linarith
      linarith
    have h := (Rat.cast_le (K := ℝ)).mpr hq1; simpa using h
  have hlog_upper : Real.log (((N + m + 2 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 + (A : ℝ) / (N : ℝ) := by
    calc Real.log (((N + m + 2 : ℕ) : ℝ) / (N : ℝ))
        = ∑ i : Fin (m + 2), Real.log (((N + i.val + 1 : ℕ) : ℝ) / ((N + i.val : ℕ) : ℝ)) :=
          (sum_log_telescope N (m + 2) hNpos).symm
      _ ≤ ∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ => log_div_le_inv (N + i.val) (by omega)
      _ ≤ 1 + (A : ℝ) / (N : ℝ) := hH_upper
  have hB_up : 5 * B ≤ 14 * N := by
    have hexp_le : (((N + m + 2 : ℕ) : ℝ) / (N : ℝ)) ≤ Real.exp (1 + (A : ℝ) / (N : ℝ)) := by
      have hpos : (0 : ℝ) < ((N + m + 2 : ℕ) : ℝ) / (N : ℝ) := by positivity
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hlog_upper
    have hAN : (A : ℝ) / (N : ℝ) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ hNreal (by norm_num)]
      have : (40 * A : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNA
      linarith
    have hexp1 : Real.exp (1 + (A : ℝ) / (N : ℝ)) ≤ 14 / 5 := by
      calc Real.exp (1 + (A : ℝ) / (N : ℝ))
          ≤ Real.exp (1 + 1 / 40) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (1 / 40) := Real.exp_add 1 (1 / 40)
        _ ≤ 2.7182818286 * (40 / 39) := by
            apply mul_le_mul Real.exp_one_lt_d9.le _ (Real.exp_pos _).le (by norm_num)
            have hneg : (39 / 40 : ℝ) ≤ Real.exp (-(1 / 40)) := by
              have := Real.add_one_le_exp (-(1 / 40 : ℝ)); linarith
            rw [Real.exp_neg] at hneg
            have hpos := Real.exp_pos (1 / 40 : ℝ)
            have hmul : (39 / 40 : ℝ) * Real.exp (1 / 40) ≤ 1 := by
              calc (39 / 40 : ℝ) * Real.exp (1 / 40)
                  ≤ (Real.exp (1 / 40))⁻¹ * Real.exp (1 / 40) :=
                    mul_le_mul_of_nonneg_right hneg hpos.le
                _ = 1 := inv_mul_cancel₀ hpos.ne'
            linarith
        _ ≤ 14 / 5 := by norm_num
    have hfrac : (((N + m + 2 : ℕ) : ℝ) / (N : ℝ)) ≤ 14 / 5 := hexp_le.trans hexp1
    have hmul : (5 : ℝ) * ((N + m + 2 : ℕ) : ℝ) ≤ 14 * (N : ℝ) := by
      rw [div_le_div_iff₀ hNreal (by norm_num)] at hfrac; linarith
    have hnat : 5 * (N + m + 2) ≤ 14 * N := by exact_mod_cast hmul
    omega
  -- Step 3: Lower bound 5 * N ≤ 2 * B
  have hB_lo : 5 * N ≤ 2 * B := by
    have hsum_le : (1 : ℝ) ≤ ∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℝ) := by
      have hq_sum : (1 : ℚ) ≤ ∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ) := by
        have h1 : (∑ i : Fin m, 1 / (a i : ℚ)) ≤ ∑ i : Fin m, 1 / ((N + i.val : ℕ) : ℚ) :=
          Finset.sum_le_sum fun i _ =>
            one_div_le_one_div_of_le (by exact_mod_cast (show 0 < N + i.val by omega))
              (by exact_mod_cast strictMono_add_le ha hlo i)
        have h2 : 1 / (q : ℚ) ≤ 1 / ((N + m : ℕ) : ℚ) :=
          one_div_le_one_div_of_le (by exact_mod_cast (show 0 < N + m by omega))
            (by exact_mod_cast hq_ge)
        have h3 : 1 / (z : ℚ) ≤ 1 / ((N + m + 1 : ℕ) : ℚ) :=
          one_div_le_one_div_of_le (by exact_mod_cast (show 0 < N + m + 1 by omega))
            (by exact_mod_cast hz_ge)
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hcast1 : ((N + (m + 1) : ℕ) : ℚ) = ((N + m + 1 : ℕ) : ℚ) := by congr 1
        rw [hcast1]
        linarith
      have h := (Rat.cast_le (K := ℝ)).mpr hq_sum; simpa using h
    have hlog_lb : 1 - 1 / (N : ℝ) ≤ Real.log (((N + m + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have hsplit : ∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℝ) =
          1 / (N : ℝ) + ∑ i : Fin (m + 1), 1 / ((N + i.val + 1 : ℕ) : ℝ) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ, add_assoc]
      have htel : ∑ i : Fin (m + 1), 1 / ((N + i.val + 1 : ℕ) : ℝ) ≤
          Real.log (((N + m + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        calc ∑ i : Fin (m + 1), 1 / ((N + i.val + 1 : ℕ) : ℝ)
            ≤ ∑ i : Fin (m + 1), Real.log (((N + i.val + 1 : ℕ) : ℝ) / ((N + i.val : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun i _ => by
                have := inv_le_log_div (N + i.val + 1) (by omega)
                simpa using this
          _ = Real.log (((N + m + 1 : ℕ) : ℝ) / (N : ℝ)) :=
              sum_log_telescope N (m + 1) hNpos
      linarith
    have hge_exp : Real.exp (1 - 1 / (N : ℝ)) ≤ (((N + m + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have hpos : (0 : ℝ) < ((N + m + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hlog_lb
    have hexp_lb : (265 / 100 : ℝ) ≤ Real.exp (1 - 1 / (N : ℝ)) := by
      have h1N : 1 / (N : ℝ) ≤ 1 / 40 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN40)
      calc (265 / 100 : ℝ)
          ≤ 2.7182818283 * (39 / 40) := by norm_num
        _ ≤ Real.exp 1 * Real.exp (-(1 / 40)) := by
            apply mul_le_mul Real.exp_one_gt_d9.le _ (by norm_num) (Real.exp_pos _).le
            have := Real.add_one_le_exp (-(1 / 40 : ℝ)); linarith
        _ = Real.exp (1 - 1 / 40) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (1 - 1 / (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hfrac : (265 / 100 : ℝ) ≤ (((N + m + 1 : ℕ) : ℝ) / (N : ℝ)) := hexp_lb.trans hge_exp
    have hmul : (265 : ℝ) * (N : ℝ) ≤ 100 * ((N + m + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hNreal] at hfrac; linarith
    have hnat : 265 * N ≤ 100 * (N + m + 1) := by exact_mod_cast hmul
    omega
  -- Step 4: Bound t^2 ≤ 18 * A * N
  have htbound' : N * t ^ 2 ≤ A * (B * (B + t)) := htbound
  have ht_sq : t ^ 2 ≤ 18 * A * N := by
    have hB3 : B ≤ 3 * N := by omega
    have ht_le : t ≤ 3 * N := by
      by_contra hgt
      push Not at hgt
      have h1 : N * t ^ 2 ≤ A * (3 * N * (t + t)) :=
        le_trans htbound' (Nat.mul_le_mul_left A (Nat.mul_le_mul hB3 (by omega)))
      have h2 : N * t * t ≤ N * (6 * A * t) := by
        calc N * t * t = N * t ^ 2 := by ring
          _ ≤ A * (3 * N * (t + t)) := h1
          _ = N * (6 * A * t) := by ring
      have h3 : t ≤ 6 * A := by
        have htpos : 0 < t := by omega
        have h2' : (N * t) * t ≤ (N * t) * (6 * A) := by
          calc (N * t) * t = N * t * t := by ring
            _ ≤ N * (6 * A * t) := h2
            _ = (N * t) * (6 * A) := by ring
        exact Nat.le_of_mul_le_mul_left h2' (Nat.mul_pos hNpos htpos)
      omega
    have h1 : N * t ^ 2 ≤ A * (3 * N * (3 * N + 3 * N)) :=
      le_trans htbound' (Nat.mul_le_mul_left A (Nat.mul_le_mul hB3 (by omega)))
    nlinarith
  -- Step 5: Harmonic exchange and outlier count
  let I : Finset ℕ := Finset.Icc N B
  let Sa : Finset ℕ := Finset.univ.image a
  let H : Finset ℕ := I \ Sa
  let O : Finset ℕ := Sa \ I
  have hI_card : I.card = m := by
    rw [Nat.card_Icc]; omega
  have hSa_card : Sa.card = m := by
    rw [Finset.card_image_of_injective _ ha.injective, Finset.card_fin]
  have hO_eq_filter : O = (Finset.univ.filter fun i => B < a i).image a := by
    ext x
    simp only [O, Sa, I, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, hnot⟩
      exact ⟨i, by have := hlo i; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, by omega⟩
  have hO_card : O.card = t := by
    rw [hO_eq_filter, Finset.card_image_of_injective _ ha.injective]
  have hH_card : H.card = t := by
    have h1 : H.card + (I ∩ Sa).card = I.card := Finset.card_sdiff_add_card_inter I Sa
    have h2 : O.card + (Sa ∩ I).card = Sa.card := Finset.card_sdiff_add_card_inter Sa I
    rw [Finset.inter_comm] at h2
    omega
  have hH_pos : ∀ h ∈ H, 0 < h := fun h hh => by
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1; omega
  have hH_le_B : ∀ h ∈ H, h ≤ B := fun h hh =>
    (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2
  have hO_gt_B : ∀ x ∈ O, B < x := fun x hx => by
    rw [hO_eq_filter] at hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hO_lt_q : ∀ x ∈ O, x < q := fun x hx => by
    rw [hO_eq_filter] at hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hq i
  have hB_pos : 0 < B := by omega
  have hexch :
      (∑ h ∈ H, (1 / (h : ℚ) - 1 / (B : ℚ))) +
      (∑ x ∈ O, (1 / (B : ℚ) - 1 / (x : ℚ))) ≤ (A : ℚ) / (N : ℚ) := by
    have hsum_I : ∑ n ∈ I, (1 / (n : ℚ)) = ∑ i : Fin m, 1 / ((N + i.val : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun n _ => ⟨n - N, by
        have := Finset.mem_Icc.mp ‹_›; omega⟩) ?_ ?_ ?_ ?_
      · intro n _; exact Finset.mem_univ _
      · intro n₁ h₁ n₂ h₂ heq
        have hn₁ := (Finset.mem_Icc.mp h₁).1
        have hn₂ := (Finset.mem_Icc.mp h₂).1
        have := congrArg Fin.val heq
        dsimp at this; omega
      · intro i _
        exact ⟨N + i.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩
      · intro n hn
        have := (Finset.mem_Icc.mp hn).1
        congr 1; exact_mod_cast (show n = N + (n - N) by omega)
    have hsum_Sa : ∑ x ∈ Sa, (1 / (x : ℚ)) = ∑ i : Fin m, 1 / (a i : ℚ) :=
      Finset.sum_image (fun i _ j _ hij => ha.injective hij)
    have hdiff : ∑ h ∈ H, (1 / (h : ℚ)) - ∑ x ∈ O, (1 / (x : ℚ)) =
        ∑ n ∈ I, (1 / (n : ℚ)) - ∑ x ∈ Sa, (1 / (x : ℚ)) := by
      have h1 : ∑ h ∈ H, (1 / (h : ℚ)) + ∑ n ∈ I ∩ Sa, (1 / (n : ℚ)) = ∑ n ∈ I, (1 / (n : ℚ)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I Sa), Finset.sdiff_union_inter]
      have h2 : ∑ x ∈ O, (1 / (x : ℚ)) + ∑ n ∈ I ∩ Sa, (1 / (n : ℚ)) = ∑ x ∈ Sa, (1 / (x : ℚ)) := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Sa I), Finset.sdiff_union_inter]
      linarith
    have hsub_le : ∑ n ∈ I, (1 / (n : ℚ)) - ∑ x ∈ Sa, (1 / (x : ℚ)) ≤ (A : ℚ) / (N : ℚ) := by
      rw [hsum_I, hsum_Sa]
      have h1 : (∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) =
          (∑ i : Fin m, 1 / ((N + i.val : ℕ) : ℚ)) +
          1 / ((N + m : ℕ) : ℚ) + 1 / ((N + m + 1 : ℕ) : ℚ) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have : N + (m + 1) = N + m + 1 := by omega
        rw [this]
      have hq1 : 1 / (q : ℚ) ≤ 1 / ((N + m : ℕ) : ℚ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (show 0 < N + m by omega))
          (by exact_mod_cast hq_ge)
      have hz1 : 1 / (z : ℚ) ≤ 1 / ((N + m + 1 : ℕ) : ℚ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (show 0 < N + m + 1 by omega))
          (by exact_mod_cast hz_ge)
      have hsc : (∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) - 1 ≤ (A : ℚ) / (N : ℚ) := by
        rw [le_div_iff₀ (by exact_mod_cast hNpos)]; linarith
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hH_card, hO_card]
    linarith
  let Obig : Finset ℕ := O.filter (fun x => 6 * B < 5 * x)
  let Osmall : Finset ℕ := O.filter (fun x => 5 * x ≤ 6 * B)
  have hObig_card : Obig.card ≤ 18 * A := by
    have hH_nn : 0 ≤ ∑ h ∈ H, (1 / (h : ℚ) - 1 / (B : ℚ)) :=
      Finset.sum_nonneg fun h hh => sub_nonneg.mpr
        (one_div_le_one_div_of_le (by exact_mod_cast hH_pos h hh) (by exact_mod_cast hH_le_B h hh))
    have hO_nn : ∀ x ∈ O, 0 ≤ 1 / (B : ℚ) - 1 / (x : ℚ) := fun x hx =>
      sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast hB_pos)
        (by exact_mod_cast (hO_gt_B x hx).le))
    have hbig_lb : (Obig.card : ℚ) * (1 / (6 * (B : ℚ))) ≤ ∑ x ∈ Obig, (1 / (B : ℚ) - 1 / (x : ℚ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' : 6 * B < 5 * x := (Finset.mem_filter.mp hx).2
      have hx_pos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
      have hB_q : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB_pos
      have : (6 : ℚ) * (B : ℚ) < 5 * (x : ℚ) := by exact_mod_cast hx'
      field_simp; linarith
    have hsub : ∑ x ∈ Obig, (1 / (B : ℚ) - 1 / (x : ℚ)) ≤ ∑ x ∈ O, (1 / (B : ℚ) - 1 / (x : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => hO_nn x hx
    have hcomb : (Obig.card : ℚ) / (6 * (B : ℚ)) ≤ (A : ℚ) / (N : ℚ) := by
      have : (Obig.card : ℚ) * (1 / (6 * (B : ℚ))) = (Obig.card : ℚ) / (6 * (B : ℚ)) := by ring
      linarith
    have hmul : (Obig.card : ℚ) * (N : ℚ) ≤ 6 * (A : ℚ) * (B : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hNpos)] at hcomb; linarith
    have hnat : Obig.card * N ≤ 6 * A * B := by exact_mod_cast hmul
    have hB3 : B ≤ 3 * N := by omega
    have h6 : 6 * A * B ≤ 6 * A * (3 * N) := Nat.mul_le_mul_left (6 * A) hB3
    have h7 : Obig.card * N ≤ (18 * A) * N := by linarith
    exact Nat.le_of_mul_le_mul_right h7 hNpos
  have hOsmall_card : Osmall.card ≤ t := by
    calc Osmall.card ≤ O.card := Finset.card_filter_le _ _
      _ = t := hO_card
  -- Step 6: Every prime p in (N, 5*N/2] divides P = (∏ H) * (∏ Osmall) * (∏ Obig) * q * z
  let Pset : Finset ℕ := (Finset.Ioc N (5 * N / 2)).filter Nat.Prime
  let P : ℕ := (∏ h ∈ H, h) * (∏ x ∈ Osmall, x) * (∏ x ∈ Obig, x) * q * z
  have hP_pos : 0 < P := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) (by omega)) (by omega)
    · exact Finset.prod_pos hH_pos
    · exact Finset.prod_pos fun x hx => by
        have := hO_gt_B x (Finset.mem_filter.mp hx).1; omega
    · exact Finset.prod_pos fun x hx => by
        have := hO_gt_B x (Finset.mem_filter.mp hx).1; omega
  have hP_dvd : ∀ p ∈ Pset, p ∣ P := by
    intro p hp
    have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_le_B : p ≤ B := by omega
    have hp_in_I : p ∈ I := Finset.mem_Icc.mpr ⟨by omega, hp_le_B⟩
    by_cases hpH : p ∈ H
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hpH) _) _) _) _
    · have hpSa : p ∈ Sa := by
        by_contra hnot
        exact hpH (Finset.mem_sdiff.mpr ⟨hp_in_I, hnot⟩)
      -- There must be some x ∈ O ∪ {q, z} divisible by p
      have hexists : (∃ x ∈ O, p ∣ x) ∨ p ∣ q ∨ p ∣ z := by
        by_contra hnone
        push Not at hnone
        rcases hnone with ⟨hnoO, hnoq, hnoz⟩
        let S : Finset ℕ := insert q (insert z Sa)
        have hq_not_Sa : q ∉ Sa := by
          intro hqSa; rcases Finset.mem_image.mp hqSa with ⟨i, _, hi⟩
          exact (lt_irrefl q) (hi ▸ hq i)
        have hz_not_Sa : z ∉ Sa := by
          intro hzSa; rcases Finset.mem_image.mp hzSa with ⟨i, _, hi⟩
          exact absurd (hi ▸ hq i) (by omega)
        have hS_sum : ∑ x ∈ S, (1 / (x : ℚ)) = 1 := by
          rw [Finset.sum_insert (by simp [hq_not_Sa, hqz.ne]),
            Finset.sum_insert hz_not_Sa,
            Finset.sum_image (fun i _ j _ hij => ha.injective hij)]
          linarith
        let M : Finset ℕ := S.filter (fun x => p ∣ x)
        let R : Finset ℕ := S.filter (fun x => ¬ p ∣ x)
        have hpM : p ∈ M := Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpSa), dvd_rfl⟩
        have hM_sub : ∀ x ∈ M, x = p ∨ x = 2 * p := by
          intro x hx
          have hxS := (Finset.mem_filter.mp hx).1
          have hpd := (Finset.mem_filter.mp hx).2
          have hxSa : x ∈ Sa := by
            rcases Finset.mem_insert.mp hxS with rfl | hxS
            · exact absurd hpd hnoq
            rcases Finset.mem_insert.mp hxS with rfl | hxS
            · exact absurd hpd hnoz
            exact hxS
          have hxI : x ∈ I := by
            by_contra hxnot
            exact hnoO x (Finset.mem_sdiff.mpr ⟨hxSa, hxnot⟩) hpd
          have hx_le : x ≤ B := (Finset.mem_Icc.mp hxI).2
          have hx_pos : 0 < x := by
            have := (Finset.mem_Icc.mp hxI).1; omega
          obtain ⟨k, rfl⟩ := hpd
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            rw [hk_eq] at hx_pos; simp at hx_pos
          have hk_le : k ≤ 2 := by
            by_contra hk3; push Not at hk3
            have : 3 * p ≤ p * k := by
              calc 3 * p = p * 3 := by ring
                _ ≤ p * k := Nat.mul_le_mul_left p hk3
            omega
          rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
          · left; ring
          · right; ring
        have hsplit : ∑ x ∈ M, (1 / (x : ℚ)) + ∑ x ∈ R, (1 / (x : ℚ)) = 1 := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          have hunion : M ∪ R = S := by ext x; simp only [Finset.mem_union, M, R, Finset.mem_filter]; tauto
          rw [hunion, hS_sum]
        have hR_pos : ∀ x ∈ R, 0 < x := by
          intro x hx
          have hxS := (Finset.mem_filter.mp hx).1
          rcases Finset.mem_insert.mp hxS with rfl | hxS
          · omega
          rcases Finset.mem_insert.mp hxS with rfl | hxS
          · omega
          rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
          have := hlo i; omega
        let L : ℕ := ∏ x ∈ R, x
        have hL_pos : 0 < L := Finset.prod_pos hR_pos
        have hL_sum_int : ∃ s : ℕ, (L : ℚ) * ∑ x ∈ R, (1 / (x : ℚ)) = (s : ℚ) := by
          refine ⟨∑ x ∈ R, L / x, ?_⟩
          rw [Finset.mul_sum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hdx : x ∣ L := Finset.dvd_prod_of_mem _ hx
          have hx_ne : (x : ℚ) ≠ 0 := by exact_mod_cast (hR_pos x hx).ne'
          rw [Nat.cast_div hdx hx_ne]; ring
        obtain ⟨s, hs⟩ := hL_sum_int
        have hnot_dvd_L : ¬ p ∣ L := by
          intro hdvd
          rw [(Nat.prime_iff.mp hprime).dvd_finset_prod_iff] at hdvd
          rcases hdvd with ⟨x, hxR, hpx⟩
          exact (Finset.mem_filter.mp hxR).2 hpx
        by_cases h2p : 2 * p ∈ M
        · have hM_eq : M = {p, 2 * p} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact hM_sub x
            · rintro (rfl | rfl); exact hpM; exact h2p
          have hM_sum : ∑ x ∈ M, (1 / (x : ℚ)) = 3 / (2 * (p : ℚ)) := by
            rw [hM_eq, Finset.sum_pair (by omega)]
            have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
            push_cast; field_simp; ring
          have hrel : (3 : ℚ) * (L : ℚ) = 2 * (p : ℚ) * ((L : ℚ) - (s : ℚ)) := by
            have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
            have hmul : (L : ℚ) * (∑ x ∈ M, (1 / (x : ℚ)) + ∑ x ∈ R, (1 / (x : ℚ))) = (L : ℚ) * 1 := by
              rw [hsplit]
            rw [mul_add, hM_sum, hs, mul_one] at hmul
            have : 3 / (2 * (p : ℚ)) * (L : ℚ) = (L : ℚ) - (s : ℚ) := by linarith
            field_simp at this ⊢; linarith
          have hs_le : s ≤ L := by
            have : (s : ℚ) ≤ (L : ℚ) := by
              have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hprime.pos
              nlinarith
            exact_mod_cast this
          have hnat : 3 * L = 2 * p * (L - s) := by
            have : (3 * L : ℚ) = ((2 * p * (L - s) : ℕ) : ℚ) := by
              push_cast [Nat.cast_sub hs_le]; linarith
            exact_mod_cast this
          have hpd3L : p ∣ 3 * L := ⟨2 * (L - s), by linarith⟩
          rcases hprime.dvd_mul.mp hpd3L with h3 | hL
          · have : p ≤ 3 := Nat.le_of_dvd (by decide) h3; omega
          · exact hnot_dvd_L hL
        · have hM_eq : M = {p} := by
            ext x; simp only [Finset.mem_singleton]
            constructor
            · intro hx; rcases hM_sub x hx with rfl | rfl; rfl; exact absurd hx h2p
            · rintro rfl; exact hpM
          have hM_sum : ∑ x ∈ M, (1 / (x : ℚ)) = 1 / (p : ℚ) := by
            rw [hM_eq, Finset.sum_singleton]
          have hrel : (L : ℚ) = (p : ℚ) * ((L : ℚ) - (s : ℚ)) := by
            have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
            have hmul : (L : ℚ) * (∑ x ∈ M, (1 / (x : ℚ)) + ∑ x ∈ R, (1 / (x : ℚ))) = (L : ℚ) * 1 := by
              rw [hsplit]
            rw [mul_add, hM_sum, hs, mul_one] at hmul
            have : 1 / (p : ℚ) * (L : ℚ) = (L : ℚ) - (s : ℚ) := by linarith
            field_simp at this ⊢; linarith
          have hs_le : s ≤ L := by
            have : (s : ℚ) ≤ (L : ℚ) := by
              have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hprime.pos
              nlinarith
            exact_mod_cast this
          have hnat : L = p * (L - s) := by
            have : (L : ℚ) = ((p * (L - s) : ℕ) : ℚ) := by
              push_cast [Nat.cast_sub hs_le]; linarith
            exact_mod_cast this
          exact hnot_dvd_L ⟨L - s, hnat⟩
      rcases hexists with ⟨x, hxO, hpx⟩ | hpq | hpz
      · by_cases hxs : 5 * x ≤ 6 * B
        · have hxsm : x ∈ Osmall := Finset.mem_filter.mpr ⟨hxO, hxs⟩
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_trans hpx (Finset.dvd_prod_of_mem _ hxsm)) _) _) _) _
        · have hxbg : x ∈ Obig := Finset.mem_filter.mpr ⟨hxO, by omega⟩
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_trans hpx (Finset.dvd_prod_of_mem _ hxbg)) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpq _) _
      · exact dvd_mul_of_dvd_right hpz _
  have hprod_le_P : (∏ p ∈ Pset, p) ≤ P := by
    have hdvd : (∏ p ∈ Pset, p) ∣ P := by
      have haux : ∀ S : Finset ℕ, S ⊆ Pset → (∏ p ∈ S, p) ∣ P := by
        intro S
        refine Finset.induction_on S (fun _ => one_dvd P) fun p S hpS ih hsub => ?_
        rw [Finset.prod_insert hpS]
        have hp_mem : p ∈ Pset := hsub (Finset.mem_insert_self p S)
        have hS_sub : S ⊆ Pset := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
        have hcop : Nat.Coprime p (∏ x ∈ S, x) := by
          refine Nat.Coprime.prod_right fun x hx => ?_
          have hx_prime : x.Prime := (Finset.mem_filter.mp (hS_sub hx)).2
          exact (Nat.coprime_primes hp_prime hx_prime).mpr fun heq => hpS (heq ▸ hx)
        exact hcop.mul_dvd_of_dvd_of_dvd (hP_dvd p hp_mem) (ih hS_sub)
      exact haux Pset (Finset.Subset.refl _)
    exact Nat.le_of_dvd hP_pos hdvd
  -- Step 7: Chebyshev lower bound on θ(5*N/2) - θ(N)
  have htheta_diff :
      θ ((5 * N / 2 : ℕ) : ℝ) - θ (N : ℝ) = ∑ p ∈ Pset, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, Nat.floor_natCast]
    have hsub : (Finset.Icc 0 N).filter Nat.Prime ⊆ (Finset.Icc 0 (5 * N / 2)).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hp'⟩
      rcases Finset.mem_Icc.mp hI with ⟨h0, hle⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0, hle.trans (by omega)⟩, hp'⟩
    rw [← Finset.sum_sdiff hsub]
    have heq : (Finset.Icc 0 (5 * N / 2)).filter Nat.Prime \ (Finset.Icc 0 N).filter Nat.Prime = Pset := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Pset, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hle⟩, hp'⟩, hnot⟩
        exact ⟨⟨by by_contra h; exact hnot ⟨⟨Nat.zero_le p, by omega⟩, hp'⟩, hle⟩, hp'⟩
      · rintro ⟨⟨hgt, hle⟩, hp'⟩
        exact ⟨⟨⟨Nat.zero_le p, hle⟩, hp'⟩, fun h => by omega⟩
    rw [heq]; ring
  have hsum_log_le_P : ∑ p ∈ Pset, Real.log (p : ℝ) ≤ Real.log (P : ℝ) := by
    have hPprod_pos : (0 : ℝ) < ((∏ p ∈ Pset, p : ℕ) : ℝ) := by
      have hp_pos : 0 < ∏ p ∈ Pset, p :=
        Finset.prod_pos fun (p : ℕ) (hp : p ∈ Pset) => (Finset.mem_filter.mp hp).2.pos
      exact_mod_cast hp_pos
    calc ∑ p ∈ Pset, Real.log (p : ℝ)
        = Real.log (∏ p ∈ Pset, (p : ℝ)) :=
          (Real.log_prod fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero).symm
      _ = Real.log ((∏ p ∈ Pset, p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ Real.log (P : ℝ) := Real.log_le_log hPprod_pos (by exact_mod_cast hprod_le_P)
  have hlog_P_le :
      Real.log (P : ℝ) ≤ (t : ℝ) * Real.log (B : ℝ) + (t : ℝ) * Real.log ((2 * B : ℕ) : ℝ) +
        ((18 * A + 2 : ℕ) : ℝ) * Real.log (z : ℝ) := by
    have h1 : (0 : ℝ) < ((∏ h ∈ H, h : ℕ) : ℝ) := by exact_mod_cast Finset.prod_pos hH_pos
    have h2 : (0 : ℝ) < ((∏ x ∈ Osmall, x : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun x hx => by
        have := hO_gt_B x (Finset.mem_filter.mp hx).1; omega
    have h3 : (0 : ℝ) < ((∏ x ∈ Obig, x : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun x hx => by
        have := hO_gt_B x (Finset.mem_filter.mp hx).1; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hlogP : Real.log (P : ℝ) =
        Real.log ((∏ h ∈ H, h : ℕ) : ℝ) + Real.log ((∏ x ∈ Osmall, x : ℕ) : ℝ) +
        Real.log ((∏ x ∈ Obig, x : ℕ) : ℝ) + Real.log (q : ℝ) + Real.log (z : ℝ) := by
      dsimp [P]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      rw [Real.log_mul (by positivity) hz_pos.ne',
        Real.log_mul (by positivity) hq_pos.ne',
        Real.log_mul (by positivity) h3.ne',
        Real.log_mul h1.ne' h2.ne']
    have hH_log : Real.log ((∏ h ∈ H, h : ℕ) : ℝ) ≤ (t : ℝ) * Real.log (B : ℝ) := by
      rw [← hH_card]
      calc Real.log ((∏ h ∈ H, h : ℕ) : ℝ)
          ≤ Real.log ((B ^ H.card : ℕ) : ℝ) := by
            apply Real.log_le_log h1
            exact_mod_cast (Finset.prod_le_pow_card H _ B fun h hh => hH_le_B h hh)
        _ = (H.card : ℝ) * Real.log (B : ℝ) := by push_cast; rw [Real.log_pow]
    have hOs_log : Real.log ((∏ x ∈ Osmall, x : ℕ) : ℝ) ≤ (t : ℝ) * Real.log ((2 * B : ℕ) : ℝ) := by
      have hle : (∏ x ∈ Osmall, x) ≤ (2 * B) ^ Osmall.card :=
        Finset.prod_le_pow_card Osmall _ (2 * B) fun x hx => by
          have := (Finset.mem_filter.mp hx).2; omega
      calc Real.log ((∏ x ∈ Osmall, x : ℕ) : ℝ)
          ≤ Real.log (((2 * B) ^ Osmall.card : ℕ) : ℝ) :=
            Real.log_le_log h2 (by exact_mod_cast hle)
        _ = (Osmall.card : ℝ) * Real.log ((2 * B : ℕ) : ℝ) := by push_cast; rw [Real.log_pow]
        _ ≤ (t : ℝ) * Real.log ((2 * B : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hOsmall_card)
            exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * B by omega))
    have hOb_log : Real.log ((∏ x ∈ Obig, x : ℕ) : ℝ) ≤ (Obig.card : ℝ) * Real.log (z : ℝ) := by
      have hle : (∏ x ∈ Obig, x) ≤ z ^ Obig.card :=
        Finset.prod_le_pow_card Obig _ z fun x hx => by
          have := hO_lt_q x (Finset.mem_filter.mp hx).1; omega
      calc Real.log ((∏ x ∈ Obig, x : ℕ) : ℝ)
          ≤ Real.log ((z ^ Obig.card : ℕ) : ℝ) := Real.log_le_log h3 (by exact_mod_cast hle)
        _ = (Obig.card : ℝ) * Real.log (z : ℝ) := by push_cast; rw [Real.log_pow]
    have hq_log : Real.log (q : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log hq_pos (by exact_mod_cast hqz.le)
    have hOb_card_r : (Obig.card : ℝ) ≤ ((18 * A : ℕ) : ℝ) := by exact_mod_cast hObig_card
    have hz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
    rw [hlogP]; push_cast at hH_log hOs_log hOb_log hOb_card_r ⊢; linarith [mul_le_mul_of_nonneg_right hOb_card_r hz_nn]
  -- Numeric estimates for Chebyshev lower bound and error terms
  have hlog2_lb : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < (70 / 100 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hM_lo : ((5 * N : ℝ) - 1) / 2 ≤ ((5 * N / 2 : ℕ) : ℝ) := by
    have : 5 * N - 1 ≤ 2 * (5 * N / 2) := by omega
    have hr : (5 * N : ℝ) - 1 ≤ 2 * ((5 * N / 2 : ℕ) : ℝ) := by
      have hcast : ((5 * N - 1 : ℕ) : ℝ) = (5 * N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [← hcast]; exact_mod_cast this
    linarith
  have hM_hi : ((5 * N / 2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    have : 5 * N / 2 ≤ 3 * N := by omega
    exact_mod_cast this
  have hsqrt_N_big : (1000 : ℝ) ≤ Real.sqrt (Real.sqrt (6 * (N : ℝ))) := by
    have h1 : (1000000000000 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_left 1000000000000 (40000000000 * A * A + 40 * A)) hN_large
    have h2 : ((1000 : ℝ) ^ 2) ^ 2 ≤ 6 * (N : ℝ) := by nlinarith
    have h3 : (1000 : ℝ) ^ 2 ≤ Real.sqrt (6 * (N : ℝ)) := Real.le_sqrt_of_sq_le h2
    exact Real.le_sqrt_of_sq_le h3
  have htheta_lb : (N : ℝ) / 4 ≤ θ ((5 * N / 2 : ℕ) : ℝ) - θ (N : ℝ) := by
    have hge := Chebyshev.theta_ge (5 * N / 2)
    have hle := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ (N : ℝ) by positivity)
    set M := ((5 * N / 2 : ℕ) : ℝ)
    have hM1 : (1 : ℝ) ≤ M := by
      change (1 : ℝ) ≤ ((5 * N / 2 : ℕ) : ℝ)
      exact_mod_cast (show 1 ≤ 5 * N / 2 by omega)
    have hM6N : M + 1 ≤ 6 * (N : ℝ) := by linarith
    have hlogM1 : Real.log (M + 1) ≤ 4 * Real.sqrt (Real.sqrt (6 * (N : ℝ))) :=
      (Real.log_le_log (by linarith) hM6N).trans (log_le_four_sqrt_sqrt (by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        linarith))
    have hlogM : Real.log M ≤ 4 * Real.sqrt (Real.sqrt (6 * (N : ℝ))) :=
      (Real.log_le_log (by linarith) (by linarith)).trans hlogM1
    have herr_M : 2 * Real.sqrt M * Real.log M + Real.log (M + 1) ≤
        12 * Real.sqrt (6 * (N : ℝ)) * Real.sqrt (Real.sqrt (6 * (N : ℝ))) := by
      have hsqM : Real.sqrt M ≤ Real.sqrt (6 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      have hss0 : 0 ≤ Real.sqrt (Real.sqrt (6 * (N : ℝ))) := Real.sqrt_nonneg _
      have hs1 : 1 ≤ Real.sqrt (6 * (N : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        exact Real.le_sqrt_of_sq_le (by linarith)
      have hp1 : Real.sqrt M * Real.log M ≤
          Real.sqrt (6 * (N : ℝ)) * (4 * Real.sqrt (Real.sqrt (6 * (N : ℝ)))) :=
        mul_le_mul hsqM hlogM (Real.log_nonneg hM1) (Real.sqrt_nonneg _)
      have hp2 : 4 * Real.sqrt (Real.sqrt (6 * (N : ℝ))) ≤
          4 * Real.sqrt (6 * (N : ℝ)) * Real.sqrt (Real.sqrt (6 * (N : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hs1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hss0)
        linarith
      linarith
    have hbound_err : 12 * Real.sqrt (6 * (N : ℝ)) * Real.sqrt (Real.sqrt (6 * (N : ℝ))) ≤
        (72 / 1000 : ℝ) * (N : ℝ) := by
      set u := Real.sqrt (Real.sqrt (6 * (N : ℝ)))
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hsq6 : Real.sqrt (6 * (N : ℝ)) = u ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      have h6N : 6 * (N : ℝ) = u ^ 4 := by
        calc 6 * (N : ℝ) = Real.sqrt (6 * (N : ℝ)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ = (u ^ 2) ^ 2 := by rw [← hsq6]
          _ = u ^ 4 := by ring
      have hkey : 12 * u ^ 3 ≤ (12 / 1000 : ℝ) * u ^ 4 := by
        have hmul : (12 : ℝ) * u ^ 3 ≤ (12 / 1000 : ℝ) * u * u ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith [hsqrt_N_big]) (pow_nonneg hu_nn 3)
        calc 12 * u ^ 3 ≤ (12 / 1000 : ℝ) * u * u ^ 3 := hmul
          _ = (12 / 1000 : ℝ) * u ^ 4 := by ring
      calc 12 * Real.sqrt (6 * (N : ℝ)) * u
          = 12 * u ^ 3 := by rw [hsq6]; ring
        _ ≤ (12 / 1000 : ℝ) * u ^ 4 := hkey
        _ = (12 / 1000 : ℝ) * (6 * (N : ℝ)) := by rw [← h6N]
        _ = (72 / 1000 : ℝ) * (N : ℝ) := by ring
    have hN1 : (1000 : ℝ) ≤ (N : ℝ) := by
      have hbig : 1000000000000 ≤ N := le_trans (le_max_left _ _) hN_large
      exact_mod_cast (show 1000 ≤ N by omega)
    have hMlog2 : ((5 * (N : ℝ) - 1) / 2) * (69 / 100 : ℝ) ≤ M * Real.log 2 :=
      mul_le_mul hM_lo hlog2_lb.le (by norm_num) (by linarith)
    have hNlog4 : Real.log 4 * (N : ℝ) ≤ 2 * (70 / 100 : ℝ) * (N : ℝ) := by
      rw [hlog4]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have ht_err : (t : ℝ) * Real.log (B : ℝ) + (t : ℝ) * Real.log ((2 * B : ℕ) : ℝ) ≤ (N : ℝ) / 8 := by
    have h2B_le : ((2 * B : ℕ) : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast (show 2 * B ≤ 6 * N by omega)
    have hB_le_6N : (B : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast (show B ≤ 6 * N by omega)
    have hlog6N : Real.log (6 * (N : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (6 * (N : ℝ))) :=
      log_le_four_sqrt_sqrt (by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
        linarith)
    have ht_log : (t : ℝ) * Real.log (B : ℝ) + (t : ℝ) * Real.log ((2 * B : ℕ) : ℝ) ≤
        8 * (t : ℝ) * Real.sqrt (Real.sqrt (6 * (N : ℝ))) := by
      have h1 : Real.log (B : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (6 * (N : ℝ))) :=
        (Real.log_le_log (by exact_mod_cast hB_pos) hB_le_6N).trans hlog6N
      have h2 : Real.log ((2 * B : ℕ) : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (6 * (N : ℝ))) :=
        (Real.log_le_log (by exact_mod_cast (show 0 < 2 * B by omega)) h2B_le).trans hlog6N
      have hm1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg t)
      have hm2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t)
      linarith
    have hsq_bound : (8 * (t : ℝ) * Real.sqrt (Real.sqrt (6 * (N : ℝ)))) ^ 2 ≤ ((N : ℝ) / 8) ^ 2 := by
      have ht_r : (t : ℝ) ^ 2 ≤ 18 * (A : ℝ) * (N : ℝ) := by exact_mod_cast ht_sq
      have hss_sq : Real.sqrt (Real.sqrt (6 * (N : ℝ))) ^ 2 = Real.sqrt (6 * (N : ℝ)) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have h6N_bound : 40000000000 * (A : ℝ) ^ 2 ≤ (N : ℝ) := by
        have h1 := le_trans (le_max_right 1000000000000 (40000000000 * A * A + 40 * A)) hN_large
        have : 40000000000 * A * A ≤ N := by omega
        have hr : (40000000000 : ℝ) * (A : ℝ) * (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hlin : (64 : ℝ) * 64 * 18 * (A : ℝ) * Real.sqrt (6 * (N : ℝ)) ≤ (N : ℝ) := by
        have hsq : ((64 : ℝ) * 64 * 18 * (A : ℝ) * Real.sqrt (6 * (N : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : ((64 : ℝ) * 64 * 18) ^ 2 * 6 * (A : ℝ) ^ 2 ≤ 40000000000 * (A : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
          have h2 : ((64 : ℝ) * 64 * 18) ^ 2 * 6 * (A : ℝ) ^ 2 ≤ (N : ℝ) := h1.trans h6N_bound
          have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg N)
          calc ((64 : ℝ) * 64 * 18 * (A : ℝ)) ^ 2 * (6 * (N : ℝ))
              = ((64 : ℝ) * 64 * 18) ^ 2 * 6 * (A : ℝ) ^ 2 * (N : ℝ) := by ring
            _ ≤ (N : ℝ) * (N : ℝ) := h3
            _ = (N : ℝ) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (Nat.cast_nonneg N)
      calc (8 * (t : ℝ) * Real.sqrt (Real.sqrt (6 * (N : ℝ)))) ^ 2
          = 64 * (t : ℝ) ^ 2 * Real.sqrt (Real.sqrt (6 * (N : ℝ))) ^ 2 := by ring
        _ = 64 * (t : ℝ) ^ 2 * Real.sqrt (6 * (N : ℝ)) := by rw [hss_sq]
        _ ≤ 64 * (18 * (A : ℝ) * (N : ℝ)) * Real.sqrt (6 * (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left ht_r (by norm_num)
        _ = (64 * 64 * 18 * (A : ℝ) * Real.sqrt (6 * (N : ℝ))) * ((N : ℝ) / 64) := by ring
        _ ≤ (N : ℝ) * ((N : ℝ) / 64) := mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = ((N : ℝ) / 8) ^ 2 := by ring
    exact ht_log.trans (le_of_sq_le_sq hsq_bound (by positivity))
  -- Step 8: Conclude 2^N ≤ z^(150*(A+1))
  have hlogz : (N : ℝ) / 8 ≤ ((18 * A + 2 : ℕ) : ℝ) * Real.log (z : ℝ) := by linarith
  have hpow : (N : ℝ) * Real.log 2 ≤ ((150 * (A + 1) : ℕ) : ℝ) * Real.log (z : ℝ) := by
    have hz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
    have h1 : (N : ℝ) * Real.log 2 ≤ (N : ℝ) := by
      calc (N : ℝ) * Real.log 2 ≤ (N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)
        _ = (N : ℝ) := mul_one _
    have h2 : (8 : ℝ) * ((18 * A + 2 : ℕ) : ℝ) ≤ ((150 * (A + 1) : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]
    have h3 := mul_le_mul_of_nonneg_right h2 hz_nn
    linarith
  have hreal_pow : (2 : ℝ) ^ N ≤ (z : ℝ) ^ (150 * (A + 1)) := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hzp : (0 : ℝ) < (z : ℝ) ^ (150 * (A + 1)) := by
      have : 0 < z := by omega
      positivity
    rw [← Real.exp_log h2p, ← Real.exp_log hzp]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    exact hpow
  refine ⟨hB_lt_q, hB_lo, hB_up, ht_sq, ?_⟩
  exact_mod_cast hreal_pow

/-- Linear `q` case (`q ≤ 2 * B`) with the proved size, outlier, and exponential tail bounds. -/
def H1 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N + m - 1
    let t := (Finset.univ.filter fun i => B < a i).card
    N * t ^ 2 ≤ A * (B * (B + t)) →
    5 * N ≤ 2 * B → 5 * B ≤ 14 * N → t ^ 2 ≤ 18 * A * N →
    ∀ q z : ℕ, B < q → q ≤ 2 * B → (∀ i, a i < q) → q < z →
      2 ^ N ≤ z ^ (150 * (A + 1)) →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

/-- Large `q` case (`2 * B < q`) with the proved size, outlier, and exponential tail bounds. -/
def H2 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m + 2), 1 / ((N + i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N + m - 1
    let t := (Finset.univ.filter fun i => B < a i).card
    N * t ^ 2 ≤ A * (B * (B + t)) →
    5 * N ≤ 2 * B → 5 * B ≤ 14 * N → t ^ 2 ≤ 18 * A * N →
    ∀ q z : ℕ, 2 * B < q → (∀ i, a i < q) → q < z →
      2 ^ N ≤ z ^ (150 * (A + 1)) →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

theorem main : H1 → H2 → OMA.R_Erdos295_erdos_295_R1_H2_R1.H2 := by
  intro h1 h2 A
  filter_upwards [h1 A, h2 A, eventually_ge_atTop (max 1000000000000 (40000000000 * A * A + 40 * A))]
    with N hN1 hN2 hNlarge
  intro m a
  dsimp only
  intro ha hlo hscaled htbound q z hNq hq hqz hEq
  obtain ⟨hB_lt_q, hB_lo, hB_up, ht_sq, hz_exp⟩ :=
    exp_tail_bound hNlarge ha hlo hscaled htbound hNq hq hqz hEq
  by_cases hq2 : q ≤ 2 * (N + m - 1)
  · exact hN1 m a ha hlo hscaled htbound hB_lo hB_up ht_sq q z hB_lt_q hq2 hq hqz hz_exp hEq
  · exact hN2 m a ha hlo hscaled htbound hB_lo hB_up ht_sq q z (by omega) hq hqz hz_exp hEq

end OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2
