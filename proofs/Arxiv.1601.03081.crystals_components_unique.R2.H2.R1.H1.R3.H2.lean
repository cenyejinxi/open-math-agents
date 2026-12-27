import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3

/-!
# Proof of `Arxiv.1601.03081.crystals_components_unique.R2.H2.R1.H1.R3.H2`

We rule out the three parabolic and orbit-slice cofactor divisibility exclusions:

1. `Q = 4 ∧ (k ∣ q * m ∨ m ∣ Q * k)`: writing `q m = c k` (resp. `4 k = c m`) gives `4 < c < q` and
   `d m = c (c - 4)` with `d = 4 q - c^2 ≥ 1` (resp. `d m = 4 (q - c)` with `d = c^2 - 4 q ≥ 1`),
   so `m < q^2`. For `2 ≤ t`, Vieta gives `q - 2 ≤ t`, so `m + 1 = 2 r t ≥ 2 (q - 1)(q - 2)`,
   impossible for `q ≥ 6`. For `t = 1`, `m = 2 q - 3` forces `d = 1`, giving `(c - 4)^2 = 11`
   or `2 q = 4 c - 3`.
2. and 3. `k ∣ m * s` with `s = t` or `s = r`: writing `m s = c k` gives `d := Q s^2 - q c^2 ≥ 1`,
   `d (m + 1) = Q s (s - c)` and `Q s < q c`, hence `4 (m + 1) < q s^2`. With
   `q t (r - t) = r^2 - 1` this yields `8 t^2 (r - t) < s^2 r`, contradicting `8 t ≤ 7 r` for
   `s = t`, and `4 (8 t^2 (r - t) - r^3) = (2 t - r)(r^2 + (3 r - 4 t)(r + 4 t)) ≥ 0` for `s = r`.
-/

namespace OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H2

lemma crystal_lo {q r t : ℕ} (ht : 2 ≤ t) (htr : t < r)
    (hc : r ^ 2 + q * t ^ 2 = q * r * t + 1) : (q : ℤ) - 2 ≤ t := by
  have hr_hi : (r : ℤ) < (q - 1) * t := by
    by_contra! hge
    nlinarith only [hc, ht, mul_nonneg (sub_nonneg.2 hge) (by omega : (0 : ℤ) ≤ r - t)]
  nlinarith only [hc, ht, mul_nonneg (by omega : (0 : ℤ) ≤ r - (t + 1))
    (by omega : (0 : ℤ) ≤ (q - 1) * t - 1 - r)]

lemma slice {q r t m Q k s c : ℕ} (hr : 1 < r) (ht : 0 < t) (htr : t < r) (hs : 0 < s)
    (hQ : 0 < Q) (hm3 : 3 ≤ m) (hmk : m < k) (hm : m + 1 = 2 * r * t)
    (hf : (q : ℤ) * t * (r - t) = r ^ 2 - 1)
    (hN : (q : ℤ) * m * (m + 1) = Q * k * (k + 1)) (hce : m * s = k * c) :
    8 * (t : ℤ) ^ 2 * (r - t) < s ^ 2 * r := by
  have h1 : (m : ℤ) * s = k * c := by exact_mod_cast hce
  have h2 : (c : ℤ) < s := by nlinarith only [h1, hmk, hs, hm3]
  have h3 : (q : ℤ) * c * (m + 1) = Q * s * (k + 1) :=
    mul_left_cancel₀ (by omega : (k : ℤ) ≠ 0)
      (by linear_combination (s : ℤ) * hN - (q : ℤ) * (m + 1) * h1)
  have h4 : (Q : ℤ) * s < q * c := by
    nlinarith only [h3, hmk, hm3, mul_pos (by omega : (0 : ℤ) < Q) (by omega : (0 : ℤ) < s)]
  have h5 : (1 : ℤ) ≤ Q * s ^ 2 - q * c ^ 2 := by
    nlinarith only [mul_pos (by omega : (0 : ℤ) < s) (by linarith only [h4] : (0 : ℤ) < q * c - Q * s),
      (by omega : (0 : ℤ) < k), (by linear_combination (q : ℤ) * c * h1 - s * h3 :
        ((Q : ℤ) * s ^ 2 - q * c ^ 2) * k = s * (q * c - Q * s))]
  have h6 : 4 * ((m : ℤ) + 1) < q * s ^ 2 := by
    nlinarith only [h5, h4, h2, hm3, mul_nonneg (Nat.cast_nonneg q) (sq_nonneg ((s : ℤ) - 2 * c)),
      (by linear_combination (Q : ℤ) * s * h1 - c * h3 :
        ((Q : ℤ) * s ^ 2 - q * c ^ 2) * (m + 1) = Q * s * (s - c))]
  nlinarith only [h6, hf, hr, hm, mul_pos (by omega : (0 : ℤ) < t) (by omega : (0 : ℤ) < r - t)]

end OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H2

open OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3_H2 in
theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R1_H1_R3.H2 := by
  intro _ q r t m Q _ _ k hr ht hR _ hc hC hm _ hm3 hmk hN1 hN2 _ hcases
  have htr : t < r := by
    by_contra! h
    nlinarith only [hc, hr, Nat.mul_le_mul_left (q * t) h]
  have hQ : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; nlinarith only [hC, hR])
  have heqN : (q : ℤ) * m * (m + 1) = Q * k * (k + 1) := by exact_mod_cast hN1.symm.trans hN2
  have hf : (q : ℤ) * t * (r - t) = r ^ 2 - 1 := by
    have : (r : ℤ) ^ 2 + q * t ^ 2 = q * r * t + 1 := by exact_mod_cast hc
    linear_combination -this
  rcases hcases with ⟨rfl, hdiv⟩ | ⟨h87, c, hce⟩ | ⟨hr2t, h43, c, hce⟩
  · have hm1 : t = 1 → (m : ℤ) = 2 * q - 3 := by
      rintro rfl
      rcases mul_eq_zero.mp (by linear_combination hf : ((r : ℤ) - 1) * (q - r - 1) = 0)
        with h | h <;> omega
    obtain ⟨hlt, hq6, ht1⟩ : (m : ℤ) < q ^ 2 ∧ (6 : ℤ) ≤ q ∧ t ≠ 1 := by
      rcases hdiv with ⟨c, hce⟩ | ⟨c, hce⟩
      · have h1 : (q : ℤ) * m = k * c := by exact_mod_cast hce
        have h2 : (c : ℤ) * (m + 1) = 4 * (k + 1) :=
          mul_left_cancel₀ (by omega : (k : ℤ) ≠ 0)
            (by linear_combination heqN - (m + 1 : ℤ) * h1)
        have h3 : (4 : ℤ) < c := by nlinarith only [h2, hmk, hm3]
        have h4 : (c : ℤ) < q := by nlinarith only [h1, hmk, hm3, h3]
        have h5 : (1 : ℤ) ≤ 4 * q - c ^ 2 := by
          nlinarith only [h4, h3, (by omega : (0 : ℤ) < k),
            (by linear_combination c * h1 - q * h2 : (4 * q - c ^ 2 : ℤ) * k = q * (c - 4))]
        have h6 : (4 * q - c ^ 2 : ℤ) * m = c * (c - 4) := by linear_combination 4 * h1 - c * h2
        refine ⟨by nlinarith only [h4, h3, h5, h6, hm3], by omega, fun ht1 => ?_⟩
        rw [hm1 ht1] at h6
        have h7 : (4 : ℤ) * q - c ^ 2 = 1 := by nlinarith only [h6, h5, h4, h3]
        rw [h7] at h6
        rcases le_or_gt c 7 with h | h <;> nlinarith only [h6, h7, h3, h]
      · have h1 : (4 : ℤ) * k = m * c := by exact_mod_cast hce
        have h2 : (q : ℤ) * (m + 1) = c * (k + 1) :=
          mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0)
            (by linear_combination heqN + (k + 1 : ℤ) * h1)
        have h3 : (4 : ℤ) < c := by nlinarith only [h1, hmk, hm3]
        have h4 : (c : ℤ) < q := by nlinarith only [h2, hmk, hm3, h3]
        have h5 : (c ^ 2 - 4 * q : ℤ) * m = 4 * (q - c) := by linear_combination -c * h1 - 4 * h2
        have h6 : (1 : ℤ) ≤ c ^ 2 - 4 * q := by nlinarith only [h5, h4, hm3]
        refine ⟨by nlinarith only [h4, h3, h5, h6, hm3], by omega, fun ht1 => ?_⟩
        rw [hm1 ht1] at h5
        have h7 : (c : ℤ) ^ 2 - 4 * q = 1 := by nlinarith only [h5, h6, h4, h3]
        rw [h7] at h5
        omega
    nlinarith only [hlt, hq6, crystal_lo (by omega) htr hc, htr, hm]
  · linarith [slice hr ht htr ht hQ hm3 hmk hm hf heqN hce, Nat.mul_le_mul_left (t ^ 2) h87]
  · linarith [slice hr ht htr (by omega) hQ hm3 hmk hm hf heqN hce,
      mul_nonneg (by omega : (0 : ℤ) ≤ 2 * t - r) (add_nonneg (sq_nonneg (r : ℤ))
        (mul_nonneg (by omega : (0 : ℤ) ≤ 3 * r - 4 * t) (by omega : (0 : ℤ) ≤ r + 4 * t)))]
