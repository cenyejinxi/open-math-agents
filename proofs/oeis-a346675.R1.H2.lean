import OMAReductions.R_oeis_a346675_R1
import Mathlib

section
open Finset

theorem OMA.solution : OMA.R_oeis_a346675_R1.H2 := by
  intro d hd6 ⟨e, he⟩
  obtain ⟨q, hq⟩ : ∃ q, e % 3 < 2 ∧ q = 30 ∨ e % 3 = 2 ∧ q = 26 := ⟨30 - e % 3 / 2 * 4, by omega⟩
  let F : Finset ℕ := {0, 2, q, 30, 30 + 2, q + d}
  have key : ∀ n, ∃ M c, 0 < M ∧ (∀ p, p.Prime → p ∣ M → ∀ f ∈ F, ¬p ∣ c + f) ∧
      ∀ x < n, x ∉ F → ∃ p, p.Prime ∧ p ∣ M ∧ p ∣ c + x := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, one_pos, fun p hp h => absurd h hp.not_dvd_one, by simp⟩
    | succ n ih =>
      obtain ⟨M, c, hM, h1, h2⟩ := ih
      by_cases hn : n ∈ F
      · exact ⟨M, c, hM, h1, fun x hx hxF => h2 x ((Nat.le_of_lt_succ hx).lt_of_ne fun h => hxF (h ▸ hn)) hxF⟩
      obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (M + n + q + d + 1)
      obtain ⟨c', h3, h4⟩ := Nat.chineseRemainder (Nat.coprime_of_lt_prime hM.ne' (by omega) pp).symm c (p - n)
      refine ⟨M * p, c', mul_pos hM pp.pos, fun r hr h f hf hrf => ?_, fun x hx hxF => ?_⟩
      · rcases hr.dvd_mul.1 h with h | h
        · exact h1 r hr h f hf (((h3.add_right f).dvd_iff h).1 hrf)
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hr pp).1 h
        simp [F] at hf
        have := Nat.eq_of_dvd_of_lt_two_mul (by omega) (((h4.add_right f).dvd_iff dvd_rfl).1 hrf) (by omega)
        exact hn (by simp [F]; omega)
      · by_cases hxn : x < n
        · obtain ⟨r, hr, h5, h6⟩ := h2 x hxn hxF
          exact ⟨r, hr, h5.mul_right p, ((h3.add_right x).dvd_iff h5).2 h6⟩
        · exact ⟨p, pp, dvd_mul_left p M, ((h4.add_right x).dvd_iff dvd_rfl).2 (by rw [show p - n + x = p by omega])⟩
  obtain ⟨M, c, hM, h1, h2⟩ := key (q + d)
  refine ⟨M, c, q, 30, hM, by omega, by omega, by omega, fun p hp => ?_, fun x _ hx hxF => ?_⟩
  · by_cases hpM : p ∣ M
    · exact ⟨0, fun f hf => by simpa using h1 p hp hpM f hf⟩
    obtain ⟨r, hr, hav⟩ : ∃ r < p, ∀ f ∈ F, f % p ≠ r := by
      by_cases h7 : p < 7
      · refine ⟨p / 5 * 3 + 1 - (q + d) % p / 4, ?_⟩
        simp [F]
        interval_cases p <;> norm_num at hp <;> omega
      obtain ⟨r, h1, h2⟩ := exists_mem_notMem_of_card_lt_card (by
        rw [card_range]; exact card_image_le.trans_lt (card_le_six.trans_lt (by omega)) : (F.image (· % p)).card < (range p).card)
      exact ⟨r, by simpa using h1, by simpa using h2⟩
    have := Fact.mk hp
    refine ⟨((M : ZMod p)⁻¹ * (-r - c)).val, fun f hf h => hav f hf ?_⟩
    rw [← ZMod.natCast_eq_zero_iff] at h
    push_cast [ZMod.natCast_zmod_val] at h
    rw [← Nat.mod_eq_of_lt hr, ← ZMod.natCast_eq_natCast_iff']
    linear_combination h + (r + c : ZMod p) * mul_inv_cancel₀ (mt (ZMod.natCast_eq_zero_iff M p).1 hpM)
  · obtain ⟨r, hr, h5, h6⟩ := h2 x hx hxF
    exact ⟨r, hr, h5, h6, by have := Nat.le_of_dvd hM h5; omega⟩

end
