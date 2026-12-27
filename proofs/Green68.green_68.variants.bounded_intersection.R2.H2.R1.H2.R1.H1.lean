import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H2_R1

/-!
# Simultaneous separators over a field

Credit: @PythonProgrammer77 (Codex, GPT-6).
Peel off disjoint minimal sets determining all polynomials of degree d.
Each costs at most d+1 degrees of a separator and has at least
(d+1)(d+2)/2 points. The remainder lies on a curve of degree at most d.
-/

section
open MvPolynomial Finset
open scoped Classical
variable {d : ℕ} {K : Type} [Field K]

/-- No nonzero polynomial of degree at most `d` vanishes on `U`. -/
def G68tests (d : ℕ) (U : Finset (Fin 2 → K)) :=
  ∀ P, (∀ x ∈ U, eval x P = 0) → P.totalDegree ≤ d → P = 0

/-- Such a set has at least `(d+1)(d+2)/2` points: the monomials `x^j y^(d+1-i)` with
`j < i ≤ d+1` stay linearly independent once evaluated on it. -/
lemma G68size {U : Finset (Fin 2 → K)} (h : G68tests d U) : (d+1)*(d+2) ≤ U.card * 2 := by
  let S := {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ d}
  have := (((basisRestrictSupport K S).linearIndependent.comp
    (fun i : Σ i : Fin (d+2), Fin i =>
      (⟨Finsupp.single 0 i.2.1 + Finsupp.single 1 (d + 1 - i.1.1),
        by simp [S, Finsupp.sum_fintype]; omega⟩ : S)) ?_).map'
    (LinearMap.pi fun a : U => (aeval a.1).toLinearMap ∘ₗ Submodule.subtype _)
    (LinearMap.ker_eq_bot'.2 fun P hP => Subtype.ext (h P.1 (congrFun hP ⟨·,·⟩)
      ((mem_restrictTotalDegree _ _ _).1 P.2)))).fintype_card_le_finrank
  · simp [Fin.sum_univ_eq_sum_range (·)] at this
    linarith [show (∑ i ∈ range (d+2), i) * 2 = (d+2) * (d+1) from sum_range_id_mul_two _]
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    simp [Finsupp.ext_iff, Fin.forall_fin_two] at e
    cases (by omega : i = k)
    cases (by omega : j = l)
    rfl

/-- A set determining the polynomials of degree `d` contains a minimal one; by minimality
every point has a separator of degree at most `d+1` on it. -/
lemma G68min {A : Finset (Fin 2 → K)} (hA : G68tests d A) :
    ∃ U ⊆ A, G68tests d U ∧ ∀ x, ∃ Q, eval x Q ≠ 0 ∧ Q.totalDegree ≤ d+1 ∧
      ∀ y ∈ U, y ≠ x → eval y Q = 0 := by
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ u ∈ A, G68tests d (A.erase u)
    · obtain ⟨u,hu,h⟩ := h
      exact (ih _ (erase_ssubset hu) h).imp fun U ⟨hU,r⟩ => ⟨hU.trans (erase_subset ..),r⟩
    unfold G68tests at h
    push Not at h
    choose! F he hF hn using h
    have hf (u) (hu : u ∈ A) : eval u (F u) ≠ 0 := fun e => hn u hu (hA _ (fun y hy => by
      by_cases h : y = u <;> simp_all) (hF u hu))
    -- the normalized separators sum to the constant 1
    have hT := sub_eq_zero.1 (hA (∑ u ∈ A, (eval u (F u))⁻¹ • F u - C 1) (fun y hy => by
      rw [map_sub, eval_C, map_sum, sum_eq_single_of_mem y hy]
      · simp_all
      intro u hu' hne
      simp_all [hne.symm])
      ((totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun u h =>
        (totalDegree_smul_le _ _).trans (hF u h))))
    refine ⟨A,Subset.rfl,hA,fun x => ?_⟩
    have := congrArg (eval x) hT
    simp at this
    obtain ⟨u,hu,hx⟩ := exists_ne_zero_of_sum_ne_zero (this.trans_ne one_ne_zero)
    by_cases hxu : x = u
    · subst x
      exact ⟨F u,hf u hu,le_add_right (hF u hu),fun y hy hy' => by simp_all⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.1 hxu
    exact ⟨F u * (X i - C (u i)),by simp_all [sub_eq_zero],
      (totalDegree_mul _ _).trans (Nat.add_le_add (hF u hu) ((totalDegree_sub _ _).trans (by simp))),
      fun y hy _ => by by_cases h : y = u <;> simp_all⟩

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H2_R1.H1 := by
  intro K _ d A
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases hA : G68tests d A
    · obtain ⟨U,hu,ht,he⟩ := G68min hA
      have hs := G68size ht
      obtain ⟨B,hB,⟨F,hF,hd,hz⟩,hb⟩ := ih _ (sdiff_ssubset hu (card_pos.1 (by nlinarith)))
      refine ⟨U ∪ B,union_subset hu (hB.trans sdiff_subset),⟨F,hF,hd,fun x hx h => by simp_all⟩,
        fun a => ?_⟩
      obtain ⟨P,hP,hp,hp'⟩ := he a
      obtain ⟨Q,hQ,hq,hq'⟩ := hb a
      refine ⟨P*Q,by simp_all,fun x hx hn => by
        simp [(mem_union.1 hx).imp (hp' x · hn) (hq x · hn)],?_⟩
      nlinarith [totalDegree_mul P Q, card_union_of_disjoint (disjoint_of_subset_right hB disjoint_sdiff)]
    unfold G68tests at hA
    push Not at hA
    obtain ⟨F,hz,hd,hF⟩ := hA
    exact ⟨∅,by simp,⟨F,hF,hd,fun x hx _ => hz x hx⟩,fun a => ⟨1,by simp⟩⟩

end
