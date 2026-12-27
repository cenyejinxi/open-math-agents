import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2_H3_R4
import Mathlib

-- Credit: @Brian-Otten

-- Step InscribedSquare.inscribed_square_problem.R2.H3.R4.H1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/290613
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/InscribedSquare.lean
-- The parent reduction suggests cubic interpolation. We perturb the
-- polynomial over the rationals using a finite family of directions.
-- On each Vandermonde chart the coefficients are rational functions.
-- Polynomial dependence gives a finite fibre off one exceptional locus.

noncomputable section

open Set Metric MvPolynomial
open scoped EuclideanGeometry

namespace SquareGeneric

variable {ι : Type} [Fintype ι]

abbrev Ix := Fin 17 × Fin 4

def proj (t : Fin 17) (x : ℝ²) : ℝ := x 0 + (t.val : ℝ) * x 1

-- The real perturbed values. Coefficients in different directions can
-- be redundant, since only one block at a time has to be recoverable.
def value (P : MvPolynomial (Fin 2) ℝ) (a : Ix → ℝ) (x : ℝ²) : ℝ :=
  eval x.ofLp P + ∑ p : Ix, proj p.1 x ^ p.2.val * a p

-- Four real coordinates for a pair of planar points.
def E : (Fin 4 → ℝ) ≃ₗ[ℝ] ℝ² × ℝ² := .ofFinrankEq _ _ (by simp)

-- For a fixed projection t, use its block of four coefficient slots to
-- record the unknown four coordinates. The other coefficients are fixed.
def fill (t : Fin 17) (a : Ix → ℝ) (v : Fin 4 → ℝ) (p : Ix) : ℝ :=
  if p.1 = t then v p.2 else a p

def form (s : Fin 17) (x : Fin 2 → MvPolynomial Ix ℝ) : MvPolynomial Ix ℝ :=
  x 0 + C (s.val : ℝ) * x 1

def target (t : Fin 17) (P : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → MvPolynomial Ix ℝ) :
    MvPolynomial Ix ℝ :=
  -(bind₁ x P + ∑ s ∈ Finset.univ.erase t, ∑ j : Fin 4, form s x ^ j.val * X (s,j))

-- A common bound on the directions absorbs small coefficients.
lemma small (N : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ c : Ix → ℝ, (∀ p, |c p| < δ) →
    ∀ x ∈ closedBall (0 : ℝ²) N, |∑ p : Ix, proj p.1 x ^ p.2.val * c p| < ε := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ²) N).exists_bound_of_continuousOn
    (f := fun x => ∑ p : Ix, |proj p.1 x ^ p.2.val|) (by unfold proj; fun_prop)
  refine ⟨ε / (|B| + 1), by positivity, fun c hc x hx => ?_⟩
  have := (Real.le_norm_self _).trans (hB x hx)
  calc _ ≤ ∑ p : Ix, |proj p.1 x ^ p.2.val| * (ε / (|B| + 1)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc p).le (abs_nonneg _))
    _ < ε := by
      rw [← Finset.sum_mul, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [le_abs_self B]

/-- Approximate a real polynomial uniformly on a fixed ball by one with
rational coefficients. The extra unit in the radius handles the zero ball. -/
lemma approxRat (P : MvPolynomial (Fin 2) ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, ∀ x ∈ closedBall (0 : ℝ²) N,
      |eval x.ofLp (Q.map (algebraMap ℚ ℝ)) - eval x.ofLp P| < ε := by
  induction P using MvPolynomial.induction_on generalizing ε with
  | C a =>
    obtain ⟨q, hq⟩ := exists_rat_near a he
    exact ⟨C q, fun x _ => by rw [map_C, eval_C, eval_C, abs_sub_comm]; exact hq⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp (half_pos he)
    obtain ⟨Q, hQ⟩ := hq (half_pos he)
    refine ⟨P + Q, fun x hx => ?_⟩
    simp only [map_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt (by linarith [hP x hx, hQ x hx])
  | mul_X p i hp =>
    obtain ⟨Q, hQ⟩ := hp (div_pos he N.cast_add_one_pos)
    refine ⟨Q * X i, fun x hx => ?_⟩
    simp only [map_mul, map_X, eval_X, ← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le x i).trans
      ((mem_closedBall_zero_iff.1 hx).trans (by linarith))) (abs_nonneg _)).trans_lt
      ((lt_div_iff₀ N.cast_add_one_pos).1 (hQ x hx))

/-- A nonzero polynomial cannot vanish on a product of small rational intervals. -/
lemma avoid (g : MvPolynomial ι ℝ) (hg : g ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ c : ι → ℚ, (∀ i, |(c i : ℝ)| < δ) ∧ eval (fun i => (c i : ℝ)) g ≠ 0 := by
  obtain ⟨q, hq, hδ⟩ := exists_rat_btwn hd
  by_contra! hn
  refine hg (funext_set (fun _ => Rat.cast '' Ioo 0 q)
    (fun _ => (Ioo_infinite (Rat.cast_pos.1 hq)).image Rat.cast_injective.injOn) fun x hx => ?_)
  choose c hc hcx using fun i => hx i (mem_univ i)
  rw [map_zero, ← show (fun i => (c i : ℝ)) = x from funext hcx]
  exact hn c fun i =>
    (abs_of_pos (Rat.cast_pos.2 (hc i).1)).trans_lt ((Rat.cast_lt.2 (hc i).2).trans hδ)

/-- Every failed projection produces a collision. A fixed ordered pair of
distinct points cannot collide in two different directions. -/
lemma separates {w : Fin 4 → ℝ²} (hw : Function.Injective w) :
    ∃ t : Fin 17, Function.Injective fun i => w i 0 + (t.val : ℝ) * w i 1 := by
  by_contra! bad
  choose i j hproj hij using fun t => Function.not_injective_iff.1 (bad t)
  obtain ⟨s, t, hst, hpair⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun u => (i u, j u)) (by simp)
  obtain ⟨hi, hj⟩ := Prod.mk.inj hpair
  have hs := hproj s
  have ht := hproj t
  rw [← hi, ← hj] at ht
  have h1 : w (i s) 1 = w (j s) 1 := mul_left_cancel₀
    (sub_ne_zero.2 (Nat.cast_injective.ne (Fin.val_injective.ne hst))) (by linear_combination hs - ht)
  have h0 : w (i s) 0 = w (j s) 0 := by linear_combination hs - (s.val : ℝ) * h1
  exact hij s (hw (PiLp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩)))

/-- Every linear observation of the four selected inputs is a polynomial,
even when the index map repeats one or more of them. -/
lemma observe (r : Fin 4 → ι) (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) :
    ∃ f : MvPolynomial ι ℝ, ∀ u, eval u f = φ fun k => u (r k) :=
  ⟨∑ k, X (r k) * C (φ fun l => if k = l then 1 else 0), fun u => by
    simp [φ.pi_apply_eq_sum_univ fun k => u (r k)]⟩

-- Adjoining the reciprocal of one polynomial cannot raise transcendence
-- degree, so one more entry than variables is dependent. Evaluating the
-- relation away from the denominator is a well-defined algebra map.
lemma coordinate_relation {D : MvPolynomial ι ℝ} (hd : D ≠ 0)
    (N : ι → MvPolynomial ι ℝ) (j : ι) :
    ∃ p : Polynomial (MvPolynomial ι ℝ), p ≠ 0 ∧
      ∀ a u : ι → ℝ, eval u D ≠ 0 → (∀ i, eval u (N i) = eval u D * a i) →
        Polynomial.eval (u j) (p.map (eval a)) = 0 := by
  let K := Localization.Away D
  let ρ := algebraMap (MvPolynomial ι ℝ) K
  let d := IsLocalization.Away.invSelf (S := K) D
  let F (o : Option ι) := o.elim (ρ (X j)) fun i => ρ (N i) * d
  have : IsDomain K := Localization.Away.isDomain hd
  have : FaithfulSMul (MvPolynomial ι ℝ) K := (faithfulSMul_iff_algebraMap_injective _ K).2
    (IsLocalization.injective K (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  obtain ⟨p, hp, hpf⟩ : ∃ p : MvPolynomial (Option ι) ℝ, p ≠ 0 ∧ aeval F p = 0 := by
    by_contra! h
    have hc := (algebraicIndependent_iff.2 fun p => not_imp_not.1 (h p)).cardinalMk_le_trdeg
    rw [← trdeg_add_eq ℝ (MvPolynomial ι ℝ),
      trdeg_eq_zero_iff.2 (IsLocalization.isAlgebraic K (.powers D))] at hc
    simp [Cardinal.mk_fintype] at hc
  refine ⟨optionEquivLeft ℝ ι p, (map_ne_zero_iff _ (optionEquivLeft ℝ ι).injective).2 hp,
    fun a u hD hN => ?_⟩
  have hu : IsUnit (eval u D) := isUnit_iff_ne_zero.2 hD
  let φ := IsLocalization.Away.liftAlgHom (S := K) (f := aeval u) D hu
  have φρ (P) : φ (ρ P) = eval u P := IsLocalization.Away.lift_eq (S := K) D hu P
  have hI : eval u D * φ d = 1 := by
    rw [← φρ, ← map_mul]
    exact (congrArg φ (IsLocalization.Away.mul_invSelf D)).trans (map_one φ)
  have key (o) : φ (F o) = o.elim (u j) a := by
    cases o
    · exact (φρ _).trans (eval_X _)
    · change φ (ρ (N _) * d) = a _
      rw [map_mul, φρ, hN, mul_right_comm, hI, one_mul]
  rw [← optionEquivLeft_elim_eval, ← funext key, ← aeval_eq_eval, ← comp_aeval_apply, hpf,
    map_zero]

-- The leading coefficients of the coordinate relations cut out the exceptional locus.
lemma finite_fiber (D : MvPolynomial ι ℝ) (N : ι → MvPolynomial ι ℝ) :
    ∃ g : MvPolynomial ι ℝ, g ≠ 0 ∧ ∀ a : ι → ℝ, eval a g ≠ 0 →
      {u : ι → ℝ | eval u D ≠ 0 ∧ ∀ i, eval u (N i) = eval u D * a i}.Finite := by
  by_cases hd : D = 0
  · exact ⟨1, one_ne_zero, fun a _ => by simp [hd]⟩
  choose p hp h using coordinate_relation hd N
  refine ⟨∏ j, (p j).leadingCoeff,
    Finset.prod_ne_zero_iff.2 fun j _ => Polynomial.leadingCoeff_ne_zero.2 (hp j), fun a ha => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at ha
  have hm (j) : (p j).map (eval a) ≠ 0 := fun h0 => ha j (Finset.mem_univ _) (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero])
  exact (Finite.pi' fun j => Polynomial.finite_setOfPred_isRoot (hm j)).subset
    fun u hu j => h j a u hu.1 hu.2

open Matrix in
-- Each choice of separating projection gives a single rational parametrization.
lemma finite_chart (t : Fin 17) (w b : Fin 4 → MvPolynomial Ix ℝ) :
    ∃ g : MvPolynomial Ix ℝ, g ≠ 0 ∧ ∀ a : Ix → ℝ, eval a g ≠ 0 →
      {v : Fin 4 → ℝ | Function.Injective (fun i => eval (fill t a v) (w i)) ∧
        ∀ i, ∑ j : Fin 4, eval (fill t a v) (w i) ^ j.val * a (t,j) =
          eval (fill t a v) (b i)}.Finite := by
  obtain ⟨g, hg, hf⟩ := finite_fiber (det (vandermonde w)) fun p =>
    if p.1 = t then (adjugate (vandermonde w) *ᵥ b) p.2 else det (vandermonde w) * X p
  refine ⟨g, hg, fun a ha => ((hf a ha).image fun u j => u (t,j)).subset ?_⟩
  rintro v ⟨hv, he⟩
  have hV : (eval (fill t a v)).mapMatrix (vandermonde w) =
      vandermonde fun i => eval (fill t a v) (w i) := by
    ext; simp [RingHom.mapMatrix_apply, vandermonde_apply]
  refine ⟨fill t a v, ⟨by rwa [RingHom.map_det, hV, det_vandermonde_ne_zero_iff], ?_⟩,
    funext fun _ => if_pos rfl⟩
  rintro ⟨s, j⟩
  by_cases h : s = t
  · subst s
    simp only [if_true]
    rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      show eval (fill t a v) ∘ b = (eval (fill t a v)).mapMatrix (vandermonde w) *ᵥ
        fun k => a (t,k) from funext fun i => by rw [hV]; exact (he i).symm,
      mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, RingHom.map_det]
    rfl
  · simp [h, fill]

lemma eval_form {u : Ix → ℝ} {x : Fin 2 → MvPolynomial Ix ℝ} {y : ℝ²}
    (hx : ∀ i, eval u (x i) = y i) (s : Fin 17) : eval u (form s x) = proj s y := by
  simp only [form, proj, map_add, map_mul, eval_C, hx]

-- All configurations separated by a given projection belong to the same chart.
lemma finite_piece (L : Fin 4 → (ℝ² × ℝ²) →ₗ[ℝ] ℝ²) (P : MvPolynomial (Fin 2) ℝ)
    (t : Fin 17) :
    ∃ g : MvPolynomial Ix ℝ, g ≠ 0 ∧ ∀ a : Ix → ℝ, eval a g ≠ 0 →
      {v | Function.Injective (fun i => proj t (L i (E v))) ∧
        ∀ i, value P a (L i (E v)) = 0}.Finite := by
  choose x hx using fun i j =>
    observe (fun k => (t,k)) (EuclideanSpace.projₗ j ∘ₗ L i ∘ₗ E.toLinearMap)
  obtain ⟨g, hg, h⟩ := finite_chart t (fun i => form t (x i)) fun i => target t P (x i)
  refine ⟨g, hg, fun a ha => (h a ha).subset ?_⟩
  rintro v ⟨hi, hz⟩
  have hxy (i j) : eval (fill t a v) (x i j) = L i (E v) j := by
    simpa [fill] using hx i j (fill t a v)
  refine ⟨by simpa only [eval_form (hxy _)] using hi, fun i => ?_⟩
  have hp : eval (fill t a v) (bind₁ (x i) P) = eval (L i (E v)).ofLp P := by
    rw [← funext (hxy i)]; exact eval₂Hom_bind₁ _ _ _ _
  have hs : ∀ s ∈ Finset.univ.erase t, ∑ j : Fin 4, eval (fill t a v) (form s (x i) ^ j.val * X (s,j)) =
      ∑ j : Fin 4, proj s (L i (E v)) ^ j.val * a (s,j) := fun s hs => by
    simp [fill, (Finset.mem_erase.1 hs).1, eval_form (hxy i)]
  have := hz i
  simp only [value, Fintype.sum_prod_type] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at this
  simp only [target, map_neg, map_add, map_sum, hp, eval_form (hxy i), Finset.sum_congr rfl hs]
  linarith

lemma finite_configurations (L : Fin 4 → (ℝ² × ℝ²) →ₗ[ℝ] ℝ²) (P : MvPolynomial (Fin 2) ℝ) :
    ∃ g : MvPolynomial Ix ℝ, g ≠ 0 ∧ ∀ a : Ix → ℝ, eval a g ≠ 0 →
      {z | Function.Injective (fun i => L i z) ∧ ∀ i, value P a (L i z) = 0}.Finite := by
  choose g hg hf using finite_piece L P
  refine ⟨∏ t, g t, Finset.prod_ne_zero_iff.2 fun t _ => hg t, fun a ha => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at ha
  refine ((finite_iUnion fun t => hf t a (ha t (Finset.mem_univ _))).image E).subset ?_
  rintro z ⟨hi, hz⟩
  obtain ⟨v, rfl⟩ := E.surjective z
  obtain ⟨t, ht⟩ := separates hi
  exact ⟨v, mem_iUnion.2 ⟨t, ht, hz⟩, rfl⟩

lemma generic_approx (L : Fin 4 → (ℝ² × ℝ²) →ₗ[ℝ] ℝ²) (P : MvPolynomial (Fin 2) ℝ)
    (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : MvPolynomial (Fin 2) ℚ,
      let q := fun x : ℝ² => eval x.ofLp (Q.map (algebraMap ℚ ℝ))
      (∀ x ∈ closedBall (0 : ℝ²) N, |q x - eval x.ofLp P| < ε) ∧
      {z : ℝ² × ℝ² | Function.Injective (fun i => L i z) ∧ ∀ i, q (L i z) = 0}.Finite := by
  obtain ⟨P₀, hP₀⟩ := approxRat P N (half_pos he)
  obtain ⟨δ, hd, hδ⟩ := small N (half_pos he)
  obtain ⟨g, hg, hf⟩ := finite_configurations L (P₀.map (algebraMap ℚ ℝ))
  obtain ⟨c, hc, hgood⟩ := avoid g hg hd
  let Q := P₀ + ∑ p : Ix, C (c p) * (X 0 + C (p.1.val : ℚ) * X 1) ^ p.2.val
  have key (x : ℝ²) : eval x.ofLp (Q.map (algebraMap ℚ ℝ)) =
      value (P₀.map (algebraMap ℚ ℝ)) (fun p => c p) x := by
    simp [Q, value, proj, mul_comm]
  refine ⟨Q, fun x hx => ?_, (hf _ hgood).subset fun z hz =>
    ⟨hz.1, fun i => (key _).symm.trans (hz.2 i)⟩⟩
  simp only [key, value, add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [hP₀ x hx, hδ _ hc x hx])

end SquareGeneric

end

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R4.H1 := by
  exact SquareGeneric.generic_approx
