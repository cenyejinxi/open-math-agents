import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R1

/-!
# Extracting many smooth points on a geometrically irreducible curve

Credit: @PythonProgrammer77 (Codex, GPT-6).
Context: Ben Green, 100 open problems, Problem 68.

Given points on a nonzero equation of degree D < p, choose the
smallest positive degree m allowing a nonzero equation on at least
the fraction m/D of the points. Any factorization over an extension
leads to two smaller equations. Descend each via a linear functional
that preserves one coefficient. The two bounds from minimality then
contradict the choice of m. A nonzero partial derivative exists, and
the same minimality bound ensures that at least 1/D of the original
points survive removal of its zeros. This works for an arbitrary
finite nonempty set, with no line incidence assumptions.
-/

section
open MvPolynomial Finset
variable {K L : Type} [Field K] [Field L] [Algebra K L]

lemma CapSets.descend {F : MvPolynomial (Fin 2) L} (hF : F ≠ 0) :
    ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree ∧
      ∀ x : Fin 2 → K, eval (algebraMap K L ∘ x) F = 0 → eval x G = 0 := by
  obtain ⟨i, hi⟩ := ne_zero_iff.1 hF
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hi
  refine ⟨∑ j ∈ F.support, monomial j (f (coeff j F)),
    ne_zero_iff.2 ⟨i, by simp [coeff_sum, coeff_monomial, hi, hf]⟩,
    totalDegree_finsetSum_le fun j hj => (totalDegree_monomial_le _ _).trans (le_totalDegree hj),
    fun x hx => ?_⟩
  rw [map_sum, ← map_zero f, ← hx, eval_eq, map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [eval_monomial, Finsupp.prod, Function.comp_apply, ← map_pow, ← map_prod]
  rw [mul_comm (coeff j F), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma CapSets.pos_degree {F : MvPolynomial (Fin 2) K} (hF : F ≠ 0) (hu : ¬IsUnit F) :
    0 < F.totalDegree :=
  Nat.pos_of_ne_zero fun h => hu (by
    rw [totalDegree_eq_zero_iff_eq_C.1 h] at hF ⊢
    exact (C_ne_zero.1 hF).isUnit.map C)

lemma CapSets.degree_drop {f : MvPolynomial (Fin 2) K} {i : Fin 2} (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, he⟩ := exists_mem_eq_sup _ (support_nonempty.2 hi) fun s => s.sum fun _ e => e
  rw [mem_support_iff, coeff_pderiv] at hm
  have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at this
  exact he.trans_lt this

lemma CapSets.some_gradient {p : ℕ} [Fact p.Prime] {F : MvPolynomial (Fin 2) (ZMod p)}
    (hd : F.totalDegree < p) (hn : 0 < F.totalDegree) : ∃ i, pderiv i F ≠ 0 := by
  by_contra! h
  refine hn.ne' ((totalDegree_eq_zero_iff _ _).2 fun m hm i => ?_)
  by_contra hi
  have a := coeff_pderiv (i := i) F (m - Finsupp.single i 1)
  have b := (monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree F i)
  rw [h, coeff_zero, Finsupp.sub_add_single_one_cancel hi, eq_comm, mul_eq_zero, ← Nat.cast_succ,
    ZMod.natCast_eq_zero_iff, Finsupp.tsub_apply, Finsupp.single_eq_same] at a
  exact a.elim (mem_support_iff.1 hm) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

theorem OMA.solution : OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R1.H3 := by
  classical
  rintro p _ A F hF hd ⟨x, hx⟩ ha
  let P (m : ℕ) := ∃ G : MvPolynomial (Fin 2) (ZMod p), G ≠ 0 ∧ G.totalDegree ≤ m ∧ 0 < m ∧
    m * #A ≤ F.totalDegree * #(A.filter fun x => eval x G = 0)
  have hF' : P F.totalDegree := ⟨F, hF, le_rfl,
    CapSets.pos_degree hF fun hu => (hu.map (eval x)).ne_zero (ha x hx), by rw [filter_true_of_mem ha]⟩
  have he : ∃ m, P m := ⟨_, hF'⟩
  obtain ⟨G, hG, hl, hm, hs⟩ := Nat.find_spec he
  have hmin : ∀ H : MvPolynomial (Fin 2) (ZMod p), H ≠ 0 → ∀ n < Nat.find he, 0 < n →
      H.totalDegree ≤ n → F.totalDegree * #(A.filter fun x => eval x H = 0) < n * #A :=
    fun H hH n hn h0 hd => not_le.1 fun h => Nat.find_min he hn ⟨H, hH, hd, h0, h⟩
  obtain ⟨y, hy⟩ :=
    card_pos.1 (Nat.pos_of_mul_pos_left ((Nat.mul_pos hm (card_pos.2 ⟨x, hx⟩)).trans_le hs))
  rw [mem_filter] at hy
  set S := A.filter fun x => eval x G = 0
  have key (L : Type) [Field L] [Algebra (ZMod p) L] :
      Irreducible (map (algebraMap (ZMod p) L) G) := by
    refine ⟨fun hu => (hu.map (eval _)).ne_zero ((map_eval _ y G).symm.trans
      (by rw [hy.2, map_zero])), fun X Y hXY => ?_⟩
    by_contra! h
    obtain ⟨hX, hY⟩ := mul_ne_zero_iff.1 (hXY ▸ (map_ne_zero_iff _
      (map_injective _ (algebraMap (ZMod p) L).injective)).2 hG : X * Y ≠ 0)
    have px := CapSets.pos_degree hX h.1
    have py := CapSets.pos_degree hY h.2
    have h3 : X.totalDegree + Y.totalDegree ≤ Nat.find he := by
      rw [← totalDegree_mul_of_isDomain hX hY, ← hXY]
      exact (Finset.sup_mono (support_map_subset _ G)).trans hl
    obtain ⟨U, hU, du, eU⟩ := CapSets.descend (K := ZMod p) hX
    obtain ⟨V, hV, dv, eV⟩ := CapSets.descend (K := ZMod p) hY
    have hsub : S ⊆ A.filter (fun x => eval x U = 0) ∪ A.filter fun x => eval x V = 0 :=
      fun a ha => by
        obtain ⟨h1, h2⟩ := mem_filter.1 ha
        have := map_eval (algebraMap _ L) a G
        rw [h2, map_zero, hXY, map_mul] at this
        exact mem_union.2 ((mul_eq_zero.1 this.symm).imp (mem_filter.2 ⟨h1, eU a ·⟩)
          (mem_filter.2 ⟨h1, eV a ·⟩))
    linarith [hmin U hU _ (by omega) px du, hmin V hV _ (by omega) py dv,
      Nat.mul_le_mul_left F.totalDegree ((card_le_card hsub).trans (card_union_le _ _)),
      Nat.mul_le_mul_right #A h3]
  have hGF := hl.trans (Nat.find_min' he hF')
  obtain ⟨i, hi⟩ := CapSets.some_gradient (hGF.trans_lt hd)
    (CapSets.pos_degree hG fun hu => (hu.map (eval y)).ne_zero hy.2)
  have h4 := CapSets.degree_drop hi
  set T := A.filter fun x => eval x (pderiv i G) = 0
  have hcut : F.totalDegree * #T ≤ (pderiv i G).totalDegree * #A := by
    obtain h | ⟨a, ha⟩ := T.eq_empty_or_nonempty
    · simp [h]
    exact (hmin _ hi _ (by omega)
      (CapSets.pos_degree hi fun hu => (hu.map (eval a)).ne_zero (mem_filter.1 ha).2) le_rfl).le
  refine ⟨G, i, S \ T, by simpa [map_id] using key (ZMod p), key _, hGF,
    sdiff_subset.trans (filter_subset _ _), ?_, fun x hx => by simp [S, T] at hx; tauto⟩
  linarith [Nat.mul_le_mul_left F.totalDegree (card_le_card_sdiff_add_card (s := S) (t := T)),
    Nat.mul_le_mul_right #A (h4.trans_le hl)]

end
