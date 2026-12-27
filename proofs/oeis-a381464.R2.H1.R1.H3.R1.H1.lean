import OMAReductions.R_oeis_a381464_R2_H1_R1_H3_R1

-- Credit: @science-prince (original proof of this step).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/336583
-- Both products lie strictly between the same consecutive squares once t is positive.
theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H3_R1.H1 := by
  rintro q r t hq hr ⟨k, rfl⟩ h
  have hp : 0 < k ^ 2 * r ^ 2 := Nat.mul_pos (by omega) (pow_pos hr _)
  rw [← mul_pow] at hp h
  have ht : 0 < t := by
    by_contra! h0
    have : t = 0 := by omega
    subst t
    simp only [zero_mul] at h
    omega
  rcases le_or_gt (k * r) t with e | e
  · have hs := Nat.pow_le_pow_left e 2
    rcases h with h | h <;> nlinarith
  · have hs := Nat.pow_le_pow_left (show t + 1 ≤ k * r from e) 2
    rcases h with h | h <;> nlinarith
