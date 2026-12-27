import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f004ea5b17530175bcfa34dc5d1685dfc607837/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H3.R1.H4.R1.H2.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Subgroup_IsArithmetic_exists_nat_mem_strictPeriods_conj.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_UpperHalfPlane_qExpansion_prod.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularForm_levelOne_eq_zero_of_lt_order_qExpansion.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularForm_eq_zero_of_lt_order_qExpansion_of_isArithmetic.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_CuspFormClass_isZeroAt_heckeU.lean
-- Adapted from work copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Integral Fourier expansions of cuspidal forms of weight two

The norm to level one gives a finite bound for the coefficients needed
to detect a form. The integral Fourier lattice therefore embeds in a
finite power of the integers. The prime operators preserve it, including
at primes dividing the level, where the diagonal term must be omitted.
-/

noncomputable section

section
open Matrix.SpecialLinearGroup ConjAct
open scoped MatrixGroups Pointwise

private theorem Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj (𝒢 : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic] : ∃ M : ℕ, 0 < M ∧ ∀ γ : SL(2, ℤ), (M : ℝ) ∈ (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ γ) • 𝒢).strictPeriods := by
  haveI : (𝒢.comap (mapGL (R := ℤ) ℝ)).FiniteIndex := Subgroup.IsArithmetic.finiteIndex_comap 𝒢
  set Λ : Subgroup SL(2, ℤ) := (𝒢.comap (mapGL (R := ℤ) ℝ)).normalCore with hΛ
  haveI : Λ.FiniteIndex := inferInstance
  haveI hN : Λ.Normal := inferInstance
  refine ⟨Λ.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun γ ↦ ?_⟩
  have hT : ModularGroup.T ^ Λ.index ∈ Λ := Λ.pow_index_mem ModularGroup.T
  have hconj : γ⁻¹ * ModularGroup.T ^ Λ.index * γ ∈ 𝒢.comap (mapGL ℝ) := by
    apply Subgroup.normalCore_le
    simpa using hN.conj_mem _ hT γ⁻¹
  have hU : ∀ m : ℤ, Matrix.GeneralLinearGroup.upperRightHom ((m : ℝ)) =
      mapGL ℝ (ModularGroup.T ^ m) := by
    intro m
    simp only [Units.ext_iff, mapGL_coe_matrix, map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow]
  have hU' := hU Λ.index
  rw [zpow_natCast, Int.cast_natCast] at hU'
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← toConjAct_inv,
    toConjAct_smul, inv_inv, hU', ← map_inv, ← map_mul, ← map_mul]
  exact hconj

end

section
open Complex Filter Function UpperHalfPlane ModularForm SlashInvariantFormClass ModularFormClass

open scoped Real MatrixGroups Topology Manifold

private theorem UpperHalfPlane.qExpansion_prod {h : ℝ} {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (F i)) 0) : qExpansion h (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion h (F i) := by
  suffices H : qExpansion h (∏ i ∈ s, F i) = ∏ i ∈ s, qExpansion h (F i) ∧
      AnalyticAt ℂ (cuspFunction h (∏ i ∈ s, F i)) 0 from H.1
  induction s using Finset.cons_induction with
  | empty =>
    have h1 : cuspFunction h (1 : ℍ → ℂ) = 1 := by
      ext q
      rcases eq_or_ne q 0 with rfl | hq
      · simp [cuspFunction, Periodic.cuspFunction]
        exact Filter.Tendsto.limUnder_eq tendsto_const_nhds
      · simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero h _ hq]
    refine ⟨by simpa using qExpansion_one h, ?_⟩
    rw [Finset.prod_empty, h1]
    exact analyticAt_const
  | cons a s ha ih =>
    have hFa : AnalyticAt ℂ (cuspFunction h (F a)) 0 := hF a (Finset.mem_cons_self a s)
    obtain ⟨ih1, ih2⟩ := ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons, Finset.prod_cons, qExpansion_mul hFa ih2, ih1]
    refine ⟨rfl, ?_⟩
    rw [cuspFunction_mul hFa.continuousAt ih2.continuousAt]
    exact hFa.mul ih2

end

section
open Complex Filter Function UpperHalfPlane ModularForm SlashInvariantFormClass ModularFormClass

open scoped Real MatrixGroups Topology Manifold

private theorem coeff_enlarged_period {h : ℝ} (hh : 0 < h) {F : ℍ → ℂ} (hper : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) h) (hhol : MDiff F) (hbdd : UpperHalfPlane.IsBoundedAtImInfty F) {M : ℕ} (hM : 0 < M) (n : ℕ) : (qExpansion (M * h) F).coeff n = if M ∣ n then (qExpansion h F).coeff (n / M) else 0 := by
  have hMh : 0 < (M : ℝ) * h := by positivity
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hper' : Periodic (F ∘ ofComplex) (((M : ℝ) * h : ℝ) : ℂ) := by
    simpa using hper.nat_mul M
  have han : AnalyticAt ℂ (cuspFunction (M * h) F) 0 :=
    analyticAt_cuspFunction_zero hMh hper' hhol hbdd

  set c : ℕ → ℂ := fun n ↦ if M ∣ n then (qExpansion h F).coeff (n / M) else 0 with hc
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam (M * h) τ ^ m) (F τ) := by
    intro τ
    have hq : Periodic.qParam h τ = Periodic.qParam (M * h) τ ^ M := by
      simp only [Periodic.qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    have hs := hasSum_qExpansion hh hper hhol hbdd τ
    simp_rw [hq, ← pow_mul] at hs
    have hinj : Injective (fun m : ℕ ↦ M * m) := mul_right_injective₀ hM.ne'
    have hsupp : ∀ x ∉ Set.range (fun m : ℕ ↦ M * m),
        (fun m ↦ c m • Periodic.qParam (M * h) τ ^ m) x = 0 := by
      intro x hx
      have : ¬ M ∣ x := by
        rintro ⟨d, rfl⟩
        exact hx ⟨d, rfl⟩
      simp [hc, this]
    refine (hinj.hasSum_iff hsupp).mp ?_
    convert hs using 1
    ext m
    simp [hc, Nat.mul_div_cancel_left _ hM]

  letI : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, fun _ _ h => h⟩
  have key := qExpansion_coeff_unique (F := ℍ → ℂ) F hMh han hsum n
  exact key.symm

private theorem ModularForm.levelOne_eq_zero_of_lt_order_qExpansion (M : ℕ) (hM : 0 < M) {k : ℤ} (F : ModularForm 𝒮ℒ k) (h : ((M * (k.toNat / 12) : ℕ) : ℕ∞) < (qExpansion (M : ℝ) F).order) : F = 0 := by
  by_contra hF

  have hq1 : qExpansion 1 F ≠ 0 := by
    rwa [Ne, ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL]
  have hord : (qExpansion 1 F).order ≠ ⊤ := by
    rwa [Ne, PowerSeries.order_eq_top]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hord
  have hle : n ≤ k.toNat / 12 := by
    refine le_of_not_gt fun hlt ↦ hF (ModularForm.sturm_bound_levelOne ?_)
    rw [← hn]
    exact_mod_cast hlt
  have hcoeff : (qExpansion 1 F).coeff n ≠ 0 := by
    have := PowerSeries.coeff_order hq1
    rwa [← hn, ENat.toNat_coe] at this

  have hper := periodic_comp_ofComplex F one_mem_strictPeriods_SL
  have : Fact (IsCusp OnePoint.infty 𝒮ℒ) := ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos
    one_mem_strictPeriods_SL⟩
  have hM' := coeff_enlarged_period one_pos hper (holo F) (bdd_at_infty F)
    hM (M * n)
  rw [mul_one, if_pos (dvd_mul_right M n), Nat.mul_div_cancel_left _ hM] at hM'
  have hordM : (qExpansion (M : ℝ) F).order ≤ (M * n : ℕ) :=
    PowerSeries.order_le _ (by rwa [hM'])
  have : ((M * n : ℕ) : ℕ∞) ≤ (M * (k.toNat / 12) : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left M hle
  exact absurd (h.trans_le (hordM.trans this)) (lt_irrefl _)

end

section
open UpperHalfPlane ModularForm SlashInvariantForm Matrix.SpecialLinearGroup ConjAct
open scoped MatrixGroups ModularForm Topology Manifold Pointwise

namespace ModularForm

private theorem analyticAt_cuspFunction_quotientFunc_common {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} (f : ModularForm 𝒢 k) {M : ℕ} (hM : 0 < M)
    (hconj : ∀ γ : SL(2, ℤ), (M : ℝ) ∈ (toConjAct (mapGL ℝ γ) • 𝒢).strictPeriods)
    (q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) :
    AnalyticAt ℂ (cuspFunction M (quotientFunc f q)) 0 := by
  induction q using Quotient.inductionOn with
  | h r =>
    obtain ⟨γ, hγ⟩ := r.2
    have hp : (M : ℝ) ∈ (toConjAct (r.1⁻¹)⁻¹ • 𝒢).strictPeriods := by
      rw [inv_inv, ← hγ]
      exact hconj γ
    exact ModularFormClass.analyticAt_cuspFunction_zero (ModularForm.translate f r.1⁻¹)
      (Nat.cast_pos.mpr hM) hp

end ModularForm

private theorem ModularForm.eq_zero_of_lt_order_qExpansion_of_isArithmetic {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] {k : ℤ} (f : ModularForm 𝒢 k) {M : ℕ} (hM : 0 < M) (hconj : ∀ γ : SL(2, ℤ), (M : ℝ) ∈ (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ γ) • 𝒢).strictPeriods) (h : ((M * ((k * 𝒢.relIndex 𝒮ℒ).toNat / 12) : ℕ) : ℕ∞) < (qExpansion M f).order) : f = 0 := by

  set F := ModularForm.norm 𝒮ℒ f with hF
  have hanalytic := f.analyticAt_cuspFunction_quotientFunc_common hM hconj
  let _ : Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := Fintype.ofFinite _

  have hprod : qExpansion M F = ∏ q : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ, qExpansion M (quotientFunc f q) := by
    rw [hF, ModularForm.coe_norm]
    exact UpperHalfPlane.qExpansion_prod Finset.univ fun q _ ↦ hanalytic q

  have hone : quotientFunc f (⟦1⟧ : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) = ⇑f := by
    rw [quotientFunc_mk]
    simp
  have horder : (qExpansion M f).order ≤ (qExpansion M F).order := by
    rw [hprod, PowerSeries.order_prod, ← hone]
    exact Finset.single_le_sum (f := fun q ↦ (qExpansion M (quotientFunc f q)).order)
      (fun _ _ ↦ zero_le) (Finset.mem_univ _)
  have hrel : 𝒢.relIndex 𝒮ℒ = Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := rfl
  have hF0 : F = 0 := by
    refine ModularForm.levelOne_eq_zero_of_lt_order_qExpansion M hM F (lt_of_lt_of_le ?_ horder)
    simpa [hrel] using h
  rw [hF, ModularForm.norm_eq_zero_iff] at hF0
  exact DFunLike.coe_injective (hF0.trans ModularForm.coe_zero.symm)

end

section
open UpperHalfPlane ModularForm SlashInvariantForm Matrix.SpecialLinearGroup ConjAct
open scoped MatrixGroups ModularForm Topology Manifold Pointwise


private lemma FourierLattice.bound (D : ℕ) [NeZero D]
    (hs : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 D).map (mapGL ℝ)).strictPeriods) :
    ∃ b : ℕ, ∀ f : CuspForm ((CongruenceSubgroup.Gamma0 D).map (mapGL ℝ)) 2,
      (∀ n : ℕ, n < b → (qExpansion 1 f).coeff n = 0) → f = 0 := by
  let Γ := (CongruenceSubgroup.Gamma0 D).map (mapGL ℝ)
  obtain ⟨M,hM,hconj⟩ := Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj Γ
  let b := M * (((2 : ℤ) * Γ.relIndex 𝒮ℒ).toNat / 12) + 1
  refine ⟨b,?_⟩
  intro f hf
  have hord : (b : ℕ∞) ≤ (qExpansion M f).order := by
    refine PowerSeries.nat_le_order _ _ ?_
    intro n hn
    have he := coeff_enlarged_period one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f hs)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hM n
    rw [mul_one] at he
    rw [he, hf (n/M) ((Nat.div_le_self n M).trans_lt hn), ite_self]
  apply CuspForm.toModularFormₗ_injective
  rw [map_zero]
  refine ModularForm.eq_zero_of_lt_order_qExpansion_of_isArithmetic _
    hM hconj (lt_of_lt_of_le ?_ hord)
  exact_mod_cast Nat.lt_succ_self _

end

namespace HeckeCosets

open CongruenceSubgroup UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ

private def repMat (q : ℕ) (j : Fin (q + 1)) : IMat :=
  if j.val = q then !![(q : ℤ), 0; 0, 1] else !![1, (j.val : ℤ); 0, (q : ℤ)]

private theorem det_repMat (q : ℕ) (j : Fin (q + 1)) : (repMat q j).det = q := by
  unfold repMat
  split <;> simp [Matrix.det_fin_two]

private theorem repMat_lower (q : ℕ) (j : Fin (q + 1)) : repMat q j 1 0 = 0 := by
  unfold repMat
  split <;> rfl

-- Modulo q the first column either vanishes or spans both columns.
private theorem factor_prime (q : ℕ) (hq : q.Prime) (A : IMat) (hd : A.det = q) :
    ∃ (j : Fin (q + 1)) (B : IMat), A = B * repMat q j := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  by_cases hz : (A 0 0 : ZMod q) = 0 ∧ (A 1 0 : ZMod q) = 0
  · obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.1
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.2
    refine ⟨Fin.last q, !![u, A 0 1; v, A 1 1], ?_⟩
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [repMat, Matrix.mul_apply, Fin.sum_univ_two, hu, hv, mul_comm]
  have hd' : (A 0 0 : ZMod q) * A 1 1 = (A 0 1 : ZMod q) * A 1 0 := by
    simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod q)) hd
  obtain ⟨t, ht, ht'⟩ : ∃ t : ZMod q, (A 0 1 : ZMod q) = (A 0 0 : ZMod q) * t ∧
      (A 1 1 : ZMod q) = (A 1 0 : ZMod q) * t := by
    by_cases ha : (A 0 0 : ZMod q) = 0
    · have hc : (A 1 0 : ZMod q) ≠ 0 := fun h => hz ⟨ha, h⟩
      refine ⟨(A 1 1 : ZMod q) / A 1 0, ?_, (mul_div_cancel₀ _ hc).symm⟩
      rw [← mul_div_assoc, eq_div_iff hc, hd']
    · refine ⟨(A 0 1 : ZMod q) / A 0 0, (mul_div_cancel₀ _ ha).symm, ?_⟩
      rw [← mul_div_assoc, eq_div_iff ha, mul_comm _ (A 0 0 : ZMod q), hd', mul_comm]
  have liftRow (i : Fin 2) (hi : (A i 1 : ZMod q) = (A i 0 : ZMod q) * t) :
      ∃ u : ℤ, A i 1 = A i 0 * t.val + u * q := by
    have hdiv : (q : ℤ) ∣ A i 1 - A i 0 * t.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.natCast_zmod_val, hi]
    obtain ⟨u, hu⟩ := hdiv
    exact ⟨u, by rw [mul_comm u, add_comm]; exact sub_eq_iff_eq_add.mp hu⟩
  obtain ⟨u, hu⟩ := liftRow 0 ht
  obtain ⟨v, hv⟩ := liftRow 1 ht'
  refine ⟨⟨t.val, Nat.lt_succ_of_lt t.val_lt⟩, !![A 0 0, u; A 1 0, v], ?_⟩
  apply Matrix.ext
  intro i k
  fin_cases i <;> fin_cases k <;>
    simp [repMat, ne_of_lt t.val_lt, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]

private theorem unique_repMat (q : ℕ) (hq : q.Prime) (i j : Fin (q + 1)) (B : IMat)
    (hb : repMat q i = B * repMat q j) : i = j := by
  letI : Fact q.Prime := ⟨hq⟩
  have entry (r s : Fin 2) := congrArg (fun A : IMat => (A r s : ZMod q)) hb
  by_cases hi : i.val = q
  · by_cases hj : j.val = q
    · exact Fin.ext (hi.trans hj.symm)
    have hc : (B 1 0 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 1 0).symm
    have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, hc, ZMod.natCast_self]
        using entry 1 1
    exact (one_ne_zero he).elim
  by_cases hj : j.val = q
  · have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_self]
        using entry 0 0
    exact (one_ne_zero he).elim
  have ha : (B 0 0 : ZMod q) = 1 := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 0 0).symm
  have he : (i.val : ZMod q) = (j.val : ZMod q) := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ha, ZMod.natCast_self]
      using entry 0 1
  have hi' : i.val < q := by omega
  have hj' : j.val < q := by omega
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he

private def wide (m q : ℕ) (j : Fin (if q ∣ m then q else q+1)) : Fin (q + 1) :=
  ⟨j.val,by have := j.isLt; split at this <;> omega⟩

private theorem translate_repMat (m q : ℕ) (hq : q.Prime) (a : Gamma0 m)
    (j : Fin (if q ∣ m then q else q+1)) :
    ∃ (k : Fin (if q ∣ m then q else q+1)) (b : Gamma0 m),
      repMat q (wide m q j) * a.val.val = b.val.val * repMat q (wide m q k) := by
  have hd : (repMat q (wide m q j) * a.val.val).det = q := by
    rw [Matrix.det_mul, det_repMat, a.val.property, mul_one]
  obtain ⟨k, B, hb⟩ := factor_prime q hq _ hd
  have hB : B.det = 1 := by
    rw [hb, Matrix.det_mul, det_repMat] at hd
    exact mul_right_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)
      (hd.trans (one_mul _).symm)
  have ha : (a.val.val 1 0 : ZMod m) = 0 := Gamma0_mem.mp a.property
  have hz : (B 1 0 : ZMod m) * (repMat q k 0 0 : ZMod m) = 0 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, repMat_lower, Int.cast_add,
      Int.cast_mul, Int.cast_zero, ha, mul_zero, zero_mul, add_zero] using
      congrArg (fun M : IMat => (M 1 0 : ZMod m)) hb.symm

  have hfinite (h : q ∣ m) : k.val ≠ q := by
    intro hk
    have hj : (wide m q j).val ≠ q := by
      exact ne_of_lt (lt_of_lt_of_eq j.isLt (if_pos h))
    have ha' : (a.val.val 1 0 : ZMod q) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha ⊢
      exact dvd_trans (by exact_mod_cast h : (q : ℤ) ∣ (m : ℤ)) ha
    have hz0 := congrArg (fun M : IMat => (M 0 0 : ZMod q)) hb
    have ha0 : (a.val.val 0 0 : ZMod q) = 0 := by
      simpa [repMat,hj,hk,Matrix.mul_apply,Fin.sum_univ_two,ha'] using hz0
    have he := congrArg (fun d : ℤ => (d : ZMod q)) a.val.property
    letI : Fact q.Prime := ⟨hq⟩
    change (a.val.val.det : ZMod q) = ((1 : ℤ) : ZMod q) at he
    rw [Matrix.det_fin_two] at he
    push_cast at he
    rw [ha0,ha',zero_mul,mul_zero,sub_zero] at he
    exact zero_ne_one he
  have hklt : k.val < (if q ∣ m then q else q+1) := by
    split
    · next h => have := hfinite h; have := k.isLt; omega
    · exact k.isLt
  have hu : IsUnit (repMat q k 0 0 : ZMod m) := by
    by_cases hk : k.val = q
    · have h : ¬ q ∣ m := fun h => hfinite h hk
      simpa [repMat, hk] using ZMod.isUnit_prime_of_not_dvd hq h
    · simp [repMat, hk]
  refine ⟨⟨k.val,hklt⟩, ⟨⟨B, hB⟩, Gamma0_mem.mpr ?_⟩, hb⟩
  exact hu.mul_left_eq_zero.mp hz


open Matrix.SpecialLinearGroup OnePoint
open scoped ModularForm Manifold

section RatCusps

variable {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}

private theorem isCusp_ratCast_smul {c : OnePoint ℝ} (hc : IsCusp c Γ) (g : GL (Fin 2) ℚ) :
    IsCusp (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • c) Γ := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨c, rfl⟩ := hc
  exact ⟨g • c, by rw [← Rat.coe_castHom, OnePoint.map_smul]⟩

private theorem isZeroAt_slash_ratCast [CuspFormClass F Γ k] (f : F) (g : GL (Fin 2) ℚ) {c : OnePoint ℝ}
    (hc : IsCusp c Γ) : c.IsZeroAt (⇑f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)) k :=
  OnePoint.IsZeroAt.smul_iff.mp (CuspFormClass.zero_at_cusps f (isCusp_ratCast_smul hc g))

end RatCusps


private theorem isZeroAt_sum {ι : Type*} {c : OnePoint ℝ} {k : ℤ} (s : Finset ι)
    {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, c.IsZeroAt (f i) k) : c.IsZeroAt (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g _
    rw [Finset.sum_empty, SlashAction.zero_slash]
    exact Filter.zero_zeroAtFilter _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def opMat (k : Type) [Field k] [CharZero k] (p : ℕ) (hp : p.Prime)
    (j : Fin (p+1)) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero ((algebraMap ℤ k).mapMatrix (repMat p j)) (by
    rw [← RingHom.map_det, det_repMat, map_natCast]
    exact Nat.cast_ne_zero.mpr hp.ne_zero)

private lemma opMat_entry (k : Type) [Field k] [CharZero k] (p : ℕ) (hp : p.Prime)
    (j : Fin (p+1)) (i l : Fin 2) :
    opMat k p hp j i l = (repMat p j i l : k) := rfl

private lemma opMat_rat (p : ℕ) (hp : p.Prime) (j : Fin (p+1)) :
    opMat ℝ p hp j = GeneralLinearGroup.map (Rat.castHom ℝ) (opMat ℚ p hp j) := by
  ext i l
  rw [GeneralLinearGroup.map_apply, opMat_entry, opMat_entry, map_intCast]

private lemma value (p : ℕ) (hp : p.Prime) (j : Fin (p+1)) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] opMat ℝ p hp j) z =
    if j.val = p then (p : ℂ) * f (ofComplex ((p : ℂ) * (z : ℂ)))
    else (p : ℂ)⁻¹ * f (ofComplex (((z : ℂ) + (j.val : ℂ)) / (p : ℂ))) := by
  let A := opMat ℝ p hp j
  have hdet : A.det.val = (p : ℝ) := by
    rw [GeneralLinearGroup.val_det_apply]
    change ((algebraMap ℤ ℝ).mapMatrix (repMat p j)).det = _
    rw [← RingHom.map_det, det_repMat, map_natCast]
  have hpos : 0 < A.det.val := by rw [hdet]; exact Nat.cast_pos.mpr hp.pos
  have hval (i k : Fin 2) : A i k = (repMat p j i k : ℝ) := rfl
  change (f ∣[(2 : ℤ)] A) z = _
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hpos, hdet]
  simp only [ContinuousAlgEquiv.refl_apply, Nat.abs_cast, Complex.ofReal_natCast]
  by_cases h : j.val = p
  · have hden : denom A z = 1 := by simp [denom,hval,repMat,h]
    have hact : ((A • z : ℍ) : ℂ) = (p : ℂ) * (z : ℂ) := by
      rw [coe_smul_of_det_pos hpos]
      simp [num,hden,hval,repMat,h]
    rw [if_pos h, ← hact, ofComplex_apply, hden]
    norm_num [mul_comm]
  · have hden : denom A z = (p : ℂ) := by simp [denom,hval,repMat,h]
    have hact : ((A • z : ℍ) : ℂ) = ((z : ℂ) + j.val) / p := by
      rw [coe_smul_of_det_pos hpos]
      simp [num,hden,hval,repMat,h]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [if_neg h, ← hact, ofComplex_apply, hden, mul_assoc, ← zpow_add₀ hp',
      show (2 : ℤ) - 1 + -2 = -1 by norm_num, _root_.zpow_neg_one, mul_comm]

private lemma permMat (m q : ℕ) (hq : q.Prime) (a : Gamma0 m) :
    ∃ (σ : Equiv.Perm (Fin (if q ∣ m then q else q+1)))
      (δ : Fin (if q ∣ m then q else q+1) → Gamma0 m), ∀ j,
      opMat ℝ q hq (wide m q j) * mapGL ℝ a.val =
        mapGL ℝ (δ j).val * opMat ℝ q hq (wide m q (σ j)) := by
  choose f δ hδ using translate_repMat m q hq a
  have hinj : Function.Injective f := by
    intro i j hij
    let B : IMat := (δ i).val.val * ((δ j).val⁻¹).val
    have hd : B * (δ j).val.val = (δ i).val.val := by
      change ((δ i).val * (δ j).val⁻¹ * (δ j).val).val = _
      rw [inv_mul_cancel_right]
    have ha : a.val.val * (a.val⁻¹).val = (1 : IMat) := by
      change (a.val * a.val⁻¹).val = _
      rw [mul_inv_cancel]
      rfl
    have he : repMat q (wide m q i) * a.val.val = B * (repMat q (wide m q j) * a.val.val) := by
      rw [hδ i, hδ j, hij, ← mul_assoc, hd]
    apply Fin.ext
    change (wide m q i).val = (wide m q j).val
    apply congrArg Fin.val
    apply unique_repMat q hq _ _ B
    calc
      repMat q (wide m q i) = repMat q (wide m q i) * a.val.val * (a.val⁻¹).val := by rw [mul_assoc, ha, mul_one]
      _ = B * repMat q (wide m q j) := by rw [he, mul_assoc B, mul_assoc (repMat q _), ha, mul_one]

  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),δ,?_⟩
  intro j
  apply Units.ext
  have he := congrArg (algebraMap ℤ ℝ).mapMatrix (hδ j)
  rw [map_mul, map_mul] at he
  exact he

private lemma hecke (m q : ℕ) [NeZero m] (hq : q.Prime)
    (f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2) :
    ∃ g : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2, ∀ z : ℍ,
      g z = (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + (j : ℂ)) / (q : ℂ))) +
        (if q ∣ m then 0 else (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ)))) := by
  let G := fun j : Fin (if q ∣ m then q else q+1) => opMat ℝ q hq (wide m q j)
  let F : ℍ → ℂ := ∑ j, ⇑f ∣[(2 : ℤ)] G j
  have hex : ∃ g : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2, ⇑g = F := by
    refine ⟨{ toFun := F
              slash_action_eq' := ?_
              holo' := MDifferentiable.sum (t := Finset.univ)
                (f := fun j => ⇑f ∣[(2 : ℤ)] G j)
                (fun j _ => (CuspFormClass.holo f).slash 2 (G j))
              zero_at_cusps' := ?_ },rfl⟩
    · rintro _ ⟨a,ha,rfl⟩
      obtain ⟨σ,δ,hδ⟩ := permMat m q hq ⟨a,ha⟩
      unfold F
      rw [SlashAction.sum_slash]
      refine Eq.trans ?_ (Equiv.sum_comp σ (fun j => ⇑f ∣[(2 : ℤ)] G j))
      refine Finset.sum_congr rfl fun j _ => ?_
      have eq : G j * mapGL ℝ a = mapGL ℝ (δ j).val * G (σ j) := hδ j
      rw [← SlashAction.slash_mul, eq, SlashAction.slash_mul,
        SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem (mapGL ℝ) (δ j).property)]
    · intro c hc
      unfold F
      refine isZeroAt_sum Finset.univ fun j _ => ?_
      unfold G
      rw [opMat_rat]
      exact isZeroAt_slash_ratCast f _ hc
  obtain ⟨g,hg⟩ := hex
  refine ⟨g,?_⟩
  intro z
  rw [hg]
  unfold F G
  simp only [Finset.sum_apply, value, wide]
  let total (d : ℕ) := ∑ j : Fin d, if j.val = q then
    (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ))) else
    (q : ℂ)⁻¹ * f (ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ)))
  change total (if q ∣ m then q else q+1) = _
  rw [Finset.mul_sum, Finset.sum_range]
  by_cases h : q ∣ m
  · rw [if_pos h, if_pos h, add_zero]
    unfold total
    exact Finset.sum_congr rfl fun i _ => by simp only [if_neg (ne_of_lt i.isLt)]
  · rw [if_neg h, if_neg h]
    unfold total
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
    · intro j _
      simp [ne_of_lt j.isLt]
    · simp

end HeckeCosets

namespace QAverage

open UpperHalfPlane

private theorem average (p : ℕ) (hp : p.Prime) (b : ℕ → ℂ) (f : ℍ → ℂ)
    (h : ∀ z : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam 1 (z : ℂ) ^ n) (f z))
    (z : ℍ) :
    HasSum (fun n : ℕ => b (p * n) * Function.Periodic.qParam 1 (z : ℂ) ^ n)
      ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
  let τ : ℕ → ℍ := fun j => ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))
  let ω := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  let q := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ))
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hq : q ^ p = Function.Periodic.qParam 1 (z : ℂ) := by
    unfold q Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, mul_comm (p : ℂ), div_mul_cancel₀ _ hp',
      Complex.ofReal_one, div_one]
  have hτ (j : ℕ) : Function.Periodic.qParam 1 (τ j : ℂ) = q * ω ^ j := by
    have hy : 0 < (((z : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos z.im_pos (by exact_mod_cast hp.pos)
    unfold τ
    rw [ofComplex_apply_of_im_pos hy, UpperHalfPlane.coe_mk]
    unfold Function.Periodic.qParam q ω
    rw [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  let d : ℕ → ℂ := fun n =>
    (p : ℂ)⁻¹ * (b n * q ^ n * ∑ j ∈ Finset.range p, (ω ^ n) ^ j)
  have hd : HasSum d ((p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (τ j)) := by
    have hs : HasSum (fun n : ℕ => ∑ j ∈ Finset.range p,
        b n * Function.Periodic.qParam 1 (τ j : ℂ) ^ n) (∑ j ∈ Finset.range p, f (τ j)) :=
      hasSum_sum (s := Finset.range p) (a := fun j => f (τ j))
        (f := fun j n => b n * Function.Periodic.qParam 1 (τ j : ℂ) ^ n)
        (fun j _ => h (τ j))
    apply (hs.mul_left ((p : ℂ)⁻¹)).congr_fun
    intro n
    unfold d
    refine congrArg ((p : ℂ)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hτ, mul_pow, ← mul_assoc, pow_right_comm ω j n]
  have hi : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ e => Nat.mul_left_cancel hp.pos e
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun m : ℕ => p * m)) : d n = 0 := by
    have hnd : ¬p ∣ n := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, hm.symm⟩
    have hprim := hω.pow_of_coprime n (hp.coprime_iff_not_dvd.mpr hnd).symm
    simp only [d, hprim.geom_sum_eq_zero hp.one_lt, mul_zero]
  apply ((hi.hasSum_iff hzero).mpr hd).congr_fun
  intro n
  simp only [Function.comp_apply, d, pow_mul, hω.pow_eq_one, hq, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [mul_comm _ (p : ℂ), inv_mul_cancel_left₀ hp']

end QAverage

namespace QHecke

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup

private theorem dilate (p : ℕ) (hp : p.Prime) (b : ℕ → ℂ) (f : ℍ → ℂ)
    (h : ∀ z : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam 1 (z : ℂ) ^ n) (f z))
    (z : ℍ) :
    HasSum (fun n : ℕ => (if p ∣ n then (p : ℂ) * b (n / p) else 0) *
        Function.Periodic.qParam 1 (z : ℂ) ^ n)
      ((p : ℂ) * f (ofComplex ((p : ℂ) * (z : ℂ)))) := by
  let g := fun n : ℕ => (if p ∣ n then (p : ℂ) * b (n / p) else 0) *
      Function.Periodic.qParam 1 (z : ℂ) ^ n
  have hi : Function.Injective (fun n : ℕ => p * n) :=
    fun _ _ e => Nat.mul_left_cancel hp.pos e
  have hz (n : ℕ) (hn : n ∉ Set.range (fun m : ℕ => p * m)) : g n = 0 := by
    have hnd : ¬ p ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    simp [g,hnd]
  have hpos : 0 < ((p : ℂ) * (z : ℂ)).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hp.pos) z.im_pos
  have hq : Function.Periodic.qParam 1 ((ofComplex ((p : ℂ) * (z : ℂ))) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) ^ p := by
    rw [ofComplex_apply_of_im_pos hpos]
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  apply (hi.hasSum_iff hz).mp
  apply ((h (ofComplex ((p : ℂ) * (z : ℂ)))).mul_left (p : ℂ)).congr_fun
  intro n
  simp only [Function.comp_apply, g, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp.pos,
    hq, pow_mul, mul_assoc]

private lemma preserve (m q : ℕ) [NeZero m] (hq : q.Prime)
    (hs : (1 : ℝ) ∈ ((Gamma0 m).map (mapGL ℝ)).strictPeriods)
    (f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2) :
    let b := fun n : ℕ => (qExpansion 1 f).coeff n
    ∃ g : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2, ∀ n : ℕ, (qExpansion 1 g).coeff n =
      b (q*n) + (if q ∣ m then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0) := by
  intro b
  obtain ⟨g,hg⟩ := HeckeCosets.hecke m q hq f
  let c := fun n : ℕ => b (q*n) +
    (if q ∣ m then 0 else if q ∣ n then (q : ℂ) * b (n/q) else 0)
  have h (z : ℍ) : HasSum (fun n : ℕ => b n * Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (f z) := ModularForm.hasSum_qExpansion f one_pos hs z
  have hc (z : ℍ) : HasSum (fun n : ℕ => c n • Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (g z) := by
    have ha := QAverage.average q hq b f h z
    have hv : HasSum (fun n : ℕ => (if q ∣ m then 0 else if q ∣ n then
          (q : ℂ) * b (n/q) else 0) * Function.Periodic.qParam 1 (z : ℂ) ^ n)
        (if q ∣ m then 0 else (q : ℂ) * f (ofComplex ((q : ℂ) * (z : ℂ)))) := by
      by_cases hqm : q ∣ m
      · simp [hqm, hasSum_zero]
      · simp only [if_neg hqm]
        exact dilate q hq b f h z
    rw [hg]
    apply (ha.add hv).congr_fun
    intro n
    simp only [c, smul_eq_mul, add_mul]
  exact ⟨g,fun n => (ModularFormClass.qExpansion_coeff_unique (f := g) one_pos hs hc n).symm⟩

end QHecke

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro D hD
  haveI : NeZero D := ⟨hD.ne'⟩
  let Γ := (Gamma0 D).map (mapGL ℝ)
  have hs : (1 : ℝ) ∈ ((Gamma0 D).map (mapGL ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  let P : CuspForm Γ 2 →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f n => (qExpansion 1 f).coeff n
      map_add' := by
        intro f g
        funext n
        simp [ModularForm.qExpansion_add one_pos hs]
      map_smul' := by
        intro z f
        funext n
        simp [ModularForm.qExpansion_smul one_pos hs] }
  let ι : (ℕ → ℤ) →+ (ℕ → ℂ) :=
    { toFun := fun u n => (u n : ℂ)
      map_zero' := by funext n; simp
      map_add' := by intro u v; funext n; simp }
  let M := ((LinearMap.range P).restrictScalars ℤ).comap ι.toIntLinearMap
  have intoM (u : ℕ → ℤ)
      (h : ∃ g : CuspForm Γ 2, ∀ n : ℕ, (qExpansion 1 g).coeff n = (u n : ℂ)) : u ∈ M := by
    obtain ⟨g,hg⟩ := h
    exact (show ∃ g, P g = ι u from ⟨g,funext hg⟩)
  have fromM (u : M) : ∃ g : CuspForm Γ 2,
      ∀ n : ℕ, (qExpansion 1 g).coeff n = (u.val n : ℂ) := by
    obtain ⟨g,hg⟩ : ∃ g, P g = ι u.val := u.property
    exact ⟨g,fun n => congrFun hg n⟩
  obtain ⟨b,hb⟩ := FourierLattice.bound D hs
  let F : M →+ (Fin b → ℤ) :=
    { toFun := fun u n => u.val n.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨g,hg⟩ := fromM u
    have hz : g = 0 := by
      apply hb
      intro n hn
      have he : u.val n = 0 := congrFun hu ⟨n,hn⟩
      rw [hg, he, Int.cast_zero]
    apply Subtype.ext
    funext n
    apply Int.cast_injective (α := ℂ)
    have h : (P g) n = (u.val n : ℂ) := hg n
    rw [hz, map_zero, Pi.zero_apply] at h
    exact h.symm.trans Int.cast_zero.symm
  refine ⟨M,Module.Finite.of_injective F.toIntLinearMap hinj,intoM,?_,?_,?_⟩
  · intro r u w
    choose g hg using fun i => fromM (u i)
    refine ⟨∑ i, w i • g i,?_⟩
    intro n
    change P (∑ i, w i • g i) n = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (w i * ·) (hg i n)
  · intro u
    obtain ⟨g,hg⟩ := fromM u
    apply Int.cast_injective (α := ℂ)
    rw [← hg, Int.cast_zero]
    exact CuspFormClass.qExpansion_coeff_zero g one_pos hs
  · intro p hp u
    obtain ⟨f,hf⟩ := fromM u
    obtain ⟨g,hg⟩ := QHecke.preserve D p hp hs f
    apply intoM
    refine ⟨g,?_⟩
    intro n
    rw [hg]
    by_cases hd : p ∣ D <;> by_cases hn : p ∣ n <;> simp [hd,hn,hf]

end
