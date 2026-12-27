import OMAReductions.R_oeis_a215486_R2_H1_R1

/-!
Proof of `oeis-a215486.R2.H1.R1.H1`:
for every odd composite squarefree `n` with `400 < n ≤ 700` and `3 ∣ n`,
`Nat.totient n` does not divide `n - 1`.

Write `n = 3 * k`. If `p ∣ k` is a prime with `¬ 3 ∣ p`, then `3 * p ∣ n`, so
`φ (3 * p) = 2 * (p - 1)` divides `φ n`; hence it suffices that `2 * (p - 1)` does not
divide `n - 1`. The prime `p = minFac (k / gcd k 55)` works for every odd `k` in range
with `¬ 3 ∣ k` (it is `minFac k` unless `5 ∣ k` or `11 ∣ k`; this matters for
`k = 155` and `k = 187`, where `p = 31` and `p = 17`); `9 ∣ n` is excluded by `Squarefree n`.
-/

lemma W {k : ℕ} (h : k / k.gcd 55 ≠ 1 ∧ ¬3 ∣ (k / k.gcd 55).minFac ∧
    (3 * k - 1) % ((3 - 1) * ((k / k.gcd 55).minFac - 1)) ≠ 0) :
    (3 * k - 1) % (3 * k).totient ≠ 0 := by
  obtain ⟨h1, h3, h⟩ := h
  rw [← Nat.totient_prime (Nat.minFac_prime h1),
    ← Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three h3] at h
  exact fun e => h (Nat.mod_eq_zero_of_dvd ((Nat.totient_dvd_of_dvd (mul_dvd_mul_left 3
    ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))).trans
    (Nat.dvd_of_mod_eq_zero e)))

theorem OMA.solution : OMA.R_oeis_a215486_R2_H1_R1.H1 := by
  rintro n _ _ ⟨t, _⟩ _ hsq h
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have := Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three
  have : 134 ≤ k := by omega
  have : k ≤ 233 := by omega
  interval_cases k <;> first | omega | exact W (by norm_num)
