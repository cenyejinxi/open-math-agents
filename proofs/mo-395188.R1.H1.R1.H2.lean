import OMAReductions.R_mo_395188_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_395188_R1_H1_R1_H2
open OMA.S_mo_395188 OMA.R_mo_395188_R1_H1_R1 MvPolynomial

variable {k r m p : ℕ} (Qs : Fin r → Fin m → MvPolynomial (Option (Fin k)) ℤ)
  (Rs : Fin r → Fin p → MvPolynomial (Option (Fin k)) ℤ)

private lemma ev_rename {n : ℕ} (e : Fin k → Fin n) (f : MvPolynomial (Option (Fin k)) ℤ)
    (x : ℚ) (y : Fin n → ℚ) : evalAt (rename (Option.map e) f) x y = evalAt f x (y ∘ e) := by
  unfold evalAt
  rw [eval₂_rename]
  congr 1
  ext (_ | _) <;> rfl

private noncomputable def poly : MvPolynomial (Option (Fin (k + p * 4))) ℤ :=
  ∏ t, (∑ i, rename (Option.map (Fin.castAdd _)) (Qs t i) ^ 2 +
    ∑ l, (rename (Option.map (Fin.castAdd _)) (Rs t l) -
      ∑ c, X (some (Fin.natAdd k (finProdFinEquiv (l, c)))) ^ 2) ^ 2)

private lemma ev_poly : ∀ q y, evalAt (poly Qs Rs) q y =
    ∏ t, (∑ i, evalAt (Qs t i) q (y ∘ Fin.castAdd _) ^ 2 +
      ∑ l, (evalAt (Rs t l) q (y ∘ Fin.castAdd _) -
        ∑ c, y (Fin.natAdd k (finProdFinEquiv (l, c))) ^ 2) ^ 2) := by
  simp only [← ev_rename]
  simp [evalAt, poly]

theorem sol : H2 := by
  intro k r m p M Qs Rs
  refine ⟨_, poly Qs Rs, by omega, fun h x hx => ?_,
    fun n => Monotone.le_iterate_of_le ?_ ?_ _ _⟩
  · obtain ⟨y, t, hQ, hR⟩ := h x hx
    have : ∀ l, ∃ u : Fin 4 → ℕ, ∑ c, (u c : ℚ) ^ 2 = evalAt (Rs t l) x fun j => y j := by
      intro l
      obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ℚ) = evalAt (Rs t l) x fun j => y j :=
        Subring.mem_bot.1 (eval₂_mem (by simp) (by simp [Option.forall]))
      lift z to ℕ using by exact_mod_cast (hR l).trans_eq hz.symm
      obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares z
      exact ⟨![a, b, c, d], by simp [Fin.sum_univ_four, ← hz]⟩
    choose u hu using this
    refine ⟨Fin.append y (Function.uncurry u ∘ finProdFinEquiv.symm), ?_⟩
    rw [ev_poly]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Function.comp_def, hQ, hu, -finProdFinEquiv_symm_apply])
  · exact fun A B h q => Or.imp_right fun ⟨hM, y, hy, e⟩ => ⟨hM, y, (h <| hy ·), e⟩
  · refine fun A q => Or.imp_right fun ⟨hM, y, hy, e⟩ => ⟨hM, y ∘ Fin.castAdd _, fun j => hy _, ?_⟩
    rw [ev_poly, Finset.prod_eq_zero_iff] at e
    obtain ⟨t, -, e⟩ := e
    simp [add_eq_zero_iff_of_nonneg, Finset.sum_nonneg, Finset.sum_eq_zero_iff_of_nonneg,
      sq_nonneg, sub_eq_zero] at e
    exact ⟨t, e.1, fun l => e.2 l ▸ by positivity⟩

end OMA.P_mo_395188_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_395188_R1_H1_R1.H2 := by
  exact OMA.P_mo_395188_R1_H1_R1_H2.sol
