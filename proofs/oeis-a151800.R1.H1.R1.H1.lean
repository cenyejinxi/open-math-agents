import OMAReductions.R_oeis_a151800_R1_H1_R1

/-!
Proof of `OMA.R_oeis_a151800_R1_H1_R1.H1`.

The only strict prime gap records in `[5, 305]` are `p ∈ {5, 7, 23, 89, 113}`,
with next primes `7, 11, 29, 97, 127` and gaps `2, 4, 6, 8, 14`.
Non-record primes are ruled out by explicit prime chains bounding each gap by
the preceding record gap. Each record prime `p` satisfies `a p < p ^ (p ^ (1/p))`
via an explicit rational exponent `m / k` with `(a p) ^ k < p ^ m` and
`(m / k) ^ p ≤ p` (both checked by `norm_num`).
-/

section

open OMA.S_oeis_a151800

private lemma a_le_of_prime {n q : ℕ} (h : n < q) (hq : q.Prime) : a n ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (n + 1)) ⟨h, hq⟩

/-- Record case: `a p ≤ ap < p ^ (m / k) ≤ p ^ (p ^ (1 / p))`. -/
private lemma bound_of_rat {p : ℕ} (ap m k : ℕ)
    (h : 1 < p ∧ 0 < k ∧ p < ap ∧ ap.Prime ∧ ap ^ k < p ^ m ∧ m ^ p ≤ p * k ^ p) :
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / p)) - p := by
  obtain ⟨hp, hk, h0, hq, h1, h2⟩ := h
  have := a_le_of_prime h0 hq
  have h3 : (m : ℝ) / k ≤ (p : ℝ) ^ ((1 : ℝ) / p) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos, Real.rpow_natCast, div_pow, div_le_iff₀] <;>
      first | exact_mod_cast h2 | positivity
  have h4 : (ap : ℝ) < (p : ℝ) ^ ((m : ℝ) / k) := by
    rw [div_eq_mul_inv, Real.rpow_natCast_mul, Real.lt_rpow_inv_iff_of_pos, Real.rpow_natCast] <;>
      first | exact_mod_cast h1 | positivity
  have h5 : ((a p - p : ℕ) : ℝ) + p ≤ ap := by exact_mod_cast (by omega : a p - p + p ≤ ap)
  linarith [Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hp.le) h3]

/-- `Chain g b x l`: every entry of `l` is a prime at most `g` above the previous entry
(the first one at most `g` above `x`), and the last entry is at least `b`. -/
private def Chain (g b : ℕ) : ℕ → List ℕ → Prop
  | x, [] => b ≤ x
  | x, y :: l => y.Prime ∧ y ≤ x + g ∧ Chain g b y l

private lemma le_of_chain {g b p : ℕ} (l : List ℕ) :
    ∀ x, Chain g b x l → x ≤ p → p < b → a p ≤ p + g := by
  induction l with
  | nil => intro x h h1 h2; simp [Chain] at h; omega
  | cons y l ih =>
    rintro x ⟨hy, h, hl⟩ h1 h2
    by_cases hp : p < y
    · exact (a_le_of_prime hp hy).trans (by omega)
    · exact ih y hl (by omega) h2

/-- Non-record case: the gap at `p` is at most the record gap `g` at `q < p`. -/
private lemma not_record {b p : ℕ} (q g : ℕ) (l : List ℕ)
    (hC : 5 ≤ q ∧ q.Prime ∧ Chain g b q l) (hg : ∀ m, q < m → m < q + g → ¬ m.Prime)
    (h1 : q < p) (h2 : p < b)
    (hrec : ∀ q, 5 ≤ q → q < p → q.Prime → a q - q < a p - p) : False := by
  have : q + g ≤ a q := (Nat.le_find_iff _ _).2 fun m hm h => hg m h.1 hm h.2
  have := le_of_chain l q hC.2.2 h1.le h2
  have := hrec q hC.1 h1 hC.2.1
  omega

theorem OMA.solution : OMA.R_oeis_a151800_R1_H1_R1.H1 := by
  intro p h5 h305 hp hrec
  by_cases h : p ≤ 7
  · interval_cases p
    · exact bound_of_rat 7 4 3 (by norm_num)
    · norm_num at hp
    · exact bound_of_rat 11 5 4 (by norm_num)
  by_cases h : p < 23
  · exact (not_record 7 4 [11, 13, 17, 19, 23] (by norm_num [Chain])
      (by intro m _ _; interval_cases m <;> norm_num) (by omega) h hrec).elim
  by_cases h : p = 23
  · subst h
    exact bound_of_rat 29 8 7 (by norm_num)
  by_cases h : p < 89
  · exact (not_record 23 6 [29, 31, 37, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89]
      (by norm_num [Chain]) (by intro m _ _; interval_cases m <;> norm_num) (by omega) h hrec).elim
  by_cases h : p = 89
  · subst h
    exact bound_of_rat 97 21 20 (by norm_num)
  by_cases h : p < 113
  · exact (not_record 89 8 [97, 103, 109, 113] (by norm_num [Chain])
      (by intro m _ _; interval_cases m <;> norm_num) (by omega) h hrec).elim
  by_cases h : p = 113
  · subst h
    exact bound_of_rat 127 25 24 (by norm_num)
  exact (not_record 113 14
    [127, 139, 151, 163, 173, 181, 193, 199, 211, 223, 233, 241, 251, 263, 277, 283, 293, 307]
    (by norm_num [Chain]) (by intro m _ _; interval_cases m <;> norm_num) (by omega)
    (by omega : p < 307) hrec).elim

end
