import OMAStatements.S_mo_356386
import Mathlib

namespace Aux356386
open OMA.S_mo_356386 CategoryTheory Limits
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

instance incl_iso (K : ChainComplex C ℕ) (i : ℕ) : IsIso (incl K (i + 1)) := inferInstanceAs (IsIso (𝟙 (K.X (i + 2))))

instance (K : ChainComplex C ℕ) (i : ℕ) : Mono (incl K i) := by
  cases i with
  | zero => exact inferInstanceAs (Mono (kernel.ι (K.d 1 0)))
  | succ i => infer_instance

lemma incl_d (K : ChainComplex C ℕ) (i : ℕ) : incl K (i + 1) ≫ K.d (i + 2) (i + 1) = (loop K).d (i + 1) i ≫ incl K i := by
  rw [show (loop K).d (i + 1) i = loopD K i from ChainComplex.of_d _ _ _]
  cases i with
  | zero => exact (Category.id_comp _).trans (kernel.lift_ι _ _ _).symm
  | succ i => exact (Category.id_comp _).trans (Category.comp_id _).symm

lemma shift_d (E : OmegaSpectrum C) (n : ℤ) (i : ℕ) :
    E.shift n (i + 1) ≫ (E.obj (n + 1)).d (i + 2) (i + 1) = (E.obj n).d (i + 1) i ≫ E.shift n i := by
  unfold OmegaSpectrum.shift
  rw [Category.assoc, incl_d, ← Category.assoc, (E.str n).comm, Category.assoc]

lemma shift_zero (E : OmegaSpectrum C) (n : ℤ) : E.shift n 0 ≫ (E.obj (n + 1)).d 1 0 = 0 := by
  rw [OmegaSpectrum.shift, Category.assoc]
  exact ((E.str n).f 0 ≫= kernel.condition ((E.obj (n + 1)).d 1 0)).trans comp_zero

lemma cplx_d (E : OmegaSpectrum C) (n : ℤ) : (cplx E).d n (n + 1) = cplxD E n := CochainComplex.of_d _ (cplxD E) n

lemma Hom_ext {E F : OmegaSpectrum C} {f g : OmegaSpectrum.Hom E F} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance (E : OmegaSpectrum C) (n : ℤ) : IsIso (E.str n) := E.isIso_str n

instance shift_iso (E : OmegaSpectrum C) (n : ℤ) (i : ℕ) : IsIso (E.shift n (i + 1)) := IsIso.comp_isIso

instance shift_mono (E : OmegaSpectrum C) (n : ℤ) (i : ℕ) : Mono (E.shift n i) := mono_comp _ _

lemma klift (E : OmegaSpectrum C) (n : ℤ) {Z : C} (g : Z ⟶ (E.obj (n + 1)).X 1) (hg : g ≫ (E.obj (n + 1)).d 1 0 = 0) :
    ∃ l : Z ⟶ (E.obj n).X 0, l ≫ E.shift n 0 = g := by
  let l0 : Z ⟶ (loop (E.obj (n + 1))).X 0 := kernel.lift _ g hg
  refine ⟨l0 ≫ inv ((E.str n).f 0), ?_⟩
  rw [OmegaSpectrum.shift, Category.assoc, IsIso.inv_hom_id_assoc]
  exact kernel.lift_ι _ _ _

/-- transport of a family from the integers m + 1 to all integers -/
def castF {P : ℤ → Type*} (G : ∀ m, P (m + 1)) (n : ℤ) : P n := (sub_add_cancel n 1) ▸ G (n - 1)

lemma castF_spec {P : ℤ → Type*} (G : ∀ m, P (m + 1)) (m : ℤ) : castF G (m + 1) = G m := by
  have key : ∀ (m' : ℤ) (h : m' + 1 = m + 1), (h ▸ G m' : P (m + 1)) = G m := by
    intro m' h
    obtain rfl : m' = m := by omega
    rfl
  exact key (m + 1 - 1) _

lemma succ_form (n : ℤ) : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩

lemma faithful : (toComplex (C := C)).Faithful := by
  refine ⟨fun {E F} f g h => ?_⟩
  have hs : ∀ i n, (f.app n).f (i + 1) = (g.app n).f (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro n
      obtain ⟨m, rfl⟩ := succ_form n
      exact HomologicalComplex.congr_hom h m
    | succ i ih =>
      intro n
      obtain ⟨m, rfl⟩ := succ_form n
      rw [← cancel_epi (E.shift m (i + 1)), f.comm, g.comm, ih]
  apply Hom_ext
  funext n
  ext i
  cases i with
  | zero => rw [← cancel_mono (F.shift n 0), ← f.comm, ← g.comm, hs]
  | succ i => exact hs i n

section full
variable {E F : OmegaSpectrum C} (φ : cplx E ⟶ cplx F)

/-- components of a map of complexes -/
def g1 (n : ℤ) : (E.obj (n + 1)).X 1 ⟶ (F.obj (n + 1)).X 1 := φ.f n

lemma g1_comm (n : ℤ) : g1 φ n ≫ cplxD F n = cplxD E n ≫ g1 φ (n + 1) := by
  rw [← cplx_d, ← cplx_d]
  exact φ.comm n (n + 1)

lemma a0_ex (n : ℤ) : ∃ l : (E.obj n).X 0 ⟶ (F.obj n).X 0, l ≫ F.shift n 0 = E.shift n 0 ≫ g1 φ n := by
  apply klift
  rw [← cancel_mono (F.shift (n + 1) 0), Category.assoc, Category.assoc]
  have := g1_comm φ n
  rw [cplxD, cplxD] at this
  rw [this, zero_comp, Category.assoc, ← Category.assoc, shift_zero E, zero_comp]

/-- the components in positive degrees -/
noncomputable def aS : ∀ (i : ℕ) (n : ℤ), (E.obj n).X (i + 1) ⟶ (F.obj n).X (i + 1)
  | 0 => castF (P := fun n => (E.obj n).X 1 ⟶ (F.obj n).X 1) (g1 φ)
  | i + 1 => castF (P := fun n => (E.obj n).X (i + 2) ⟶ (F.obj n).X (i + 2)) (fun m => inv (E.shift m (i + 1)) ≫ aS i m ≫ F.shift m (i + 1))

/-- all components -/
noncomputable def aa : ∀ (i : ℕ) (n : ℤ), (E.obj n).X i ⟶ (F.obj n).X i
  | 0 => fun n => (a0_ex φ n).choose
  | i + 1 => aS φ i

lemma aa_one (m : ℤ) : aa φ 1 (m + 1) = g1 φ m := castF_spec (P := fun n => (E.obj n).X 1 ⟶ (F.obj n).X 1) (g1 φ) m

lemma aa_shift (i : ℕ) (n : ℤ) : E.shift n i ≫ aa φ (i + 1) (n + 1) = aa φ i n ≫ F.shift n i := by
  cases i with
  | zero =>
    rw [aa_one]
    exact (a0_ex φ n).choose_spec.symm
  | succ i =>
    rw [show aa φ (i + 2) (n + 1) = _ from
      castF_spec (P := fun n => (E.obj n).X (i + 2) ⟶ (F.obj n).X (i + 2)) (fun m => inv (E.shift m (i + 1)) ≫ aS φ i m ≫ F.shift m (i + 1)) n, IsIso.hom_inv_id_assoc]
    rfl

lemma aa_comm (i : ℕ) : ∀ n, aa φ (i + 1) n ≫ (F.obj n).d (i + 1) i = (E.obj n).d (i + 1) i ≫ aa φ i n := by
  induction i with
  | zero =>
    intro n
    obtain ⟨m, rfl⟩ := succ_form n
    rw [← cancel_mono (F.shift (m + 1) 0), Category.assoc, Category.assoc, ← aa_shift, aa_one, aa_one]
    have := g1_comm φ m
    rw [cplxD, cplxD, Category.assoc] at this
    exact this
  | succ i ih =>
    intro n
    obtain ⟨m, rfl⟩ := succ_form n
    rw [← cancel_epi (E.shift m (i + 1)), ← Category.assoc, aa_shift, Category.assoc, shift_d F, ← Category.assoc, ih, ← Category.assoc, shift_d E, Category.assoc,
      Category.assoc, aa_shift]

/-- the lift -/
noncomputable def lift : E ⟶ F where
  app n := ChainComplex.ofHom (fun i => aa φ i n) (fun i => aa_comm φ i n)
  comm n i := aa_shift φ i n
end full

lemma full : (toComplex (C := C)).Full := by
  refine ⟨fun {E F} φ => ⟨lift φ, ?_⟩⟩
  ext n
  exact aa_one φ n

section mkstr
variable {K L : ChainComplex C ℕ} (c : ∀ i, K.X i ⟶ L.X (i + 1)) (h0 : c 0 ≫ L.d 1 0 = 0) (hc : ∀ i, c (i + 1) ≫ L.d (i + 2) (i + 1) = K.d (i + 1) i ≫ c i)

/-- components of a map to the loop complex -/
noncomputable def strF : ∀ i, K.X i ⟶ (loop L).X i
  | 0 => kernel.lift (L.d 1 0) (c 0) h0
  | i + 1 => c (i + 1)

lemma strF_incl (i : ℕ) : strF c h0 i ≫ incl L i = c i := by
  cases i with
  | zero => exact kernel.lift_ι _ _ _
  | succ i => exact Category.comp_id _

/-- a map to the loop complex -/
noncomputable def mkStr : K ⟶ loop L := ChainComplex.ofHom (strF c h0) (fun i => by
  rw [← cancel_mono (incl L i), Category.assoc, Category.assoc, ← incl_d, strF_incl, ← Category.assoc, strF_incl, hc])

lemma mkStr_iso (hi : ∀ i, IsIso (c (i + 1))) (hm : Mono (c 0)) (r : kernel (L.d 1 0) ⟶ K.X 0) (hr : r ≫ c 0 = kernel.ι (L.d 1 0)) : IsIso (mkStr c h0 hc) := by
  have : ∀ i, IsIso ((mkStr c h0 hc).f i) := by
    rintro (_ | i)
    · let r' : (loop L).X 0 ⟶ K.X 0 := r
      have hr' : r' ≫ c 0 = incl L 0 := hr
      change IsIso (strF c h0 0)
      refine ⟨r', ?_, ?_⟩
      · rw [← cancel_mono (c 0), Category.assoc, hr', strF_incl, Category.id_comp]
      · rw [← cancel_mono (incl L 0), Category.assoc, strF_incl, hr', Category.id_comp]
    · exact hi i
  exact HomologicalComplex.Hom.isIso_of_components _
end mkstr

section ess
variable (K : CochainComplex C ℤ)

/-- objects of the truncations -/
noncomputable def tX (n : ℤ) : ℕ → C
  | 0 => kernel (K.d n (n + 1))
  | i + 1 => K.X (n - ((i : ℤ) + 1))

/-- differentials of the truncations -/
noncomputable def tD (n : ℤ) : ∀ i : ℕ, tX K n (i + 1) ⟶ tX K n i
  | 0 => kernel.lift (K.d n (n + 1)) (K.d (n - (((0 : ℕ) : ℤ) + 1)) n) (K.d_comp_d _ _ _)
  | i + 1 => K.d (n - (((i + 1 : ℕ) : ℤ) + 1)) (n - ((i : ℤ) + 1))

/-- inclusion in the complex -/
noncomputable def tI (n : ℤ) : tX K n 0 ⟶ K.X n := kernel.ι (K.d n (n + 1))

lemma tD_I (n : ℤ) : tD K n 0 ≫ tI K n = K.d (n - (((0 : ℕ) : ℤ) + 1)) n := kernel.lift_ι _ _ _

instance (n : ℤ) : Mono (tI K n) := inferInstanceAs (Mono (kernel.ι (K.d n (n + 1))))

/-- the truncations -/
noncomputable def tr (n : ℤ) : ChainComplex C ℕ := ChainComplex.of (tX K n) (tD K n) (fun i => by
  cases i with
  | zero =>
    rw [← cancel_mono (tI K n), Category.assoc, tD_I, zero_comp]
    exact K.d_comp_d _ _ _
  | succ i => exact K.d_comp_d _ _ _)

lemma tr_d (n : ℤ) (i : ℕ) : (tr K n).d (i + 1) i = tD K n i := ChainComplex.of_d (tX K n) (tD K n) i

lemma dtI (n b : ℤ) (h : n = b) : tD K n 0 ≫ tI K n ≫ (K.XIsoOfEq h).hom = K.d (n - (((0 : ℕ) : ℤ) + 1)) b :=
  (Category.assoc _ _ _).symm.trans ((tD_I K n =≫ (K.XIsoOfEq h).hom).trans (HomologicalComplex.d_comp_XIsoOfEq_hom K h _))

lemma dtI2 (n b b' : ℤ) (h : n = b) (h' : b = b') : (tD K n 0 ≫ tI K n ≫ (K.XIsoOfEq h).hom) ≫ (K.XIsoOfEq h').hom = K.d (n - (((0 : ℕ) : ℤ) + 1)) b' :=
  (dtI K n b h =≫ (K.XIsoOfEq h').hom).trans (HomologicalComplex.d_comp_XIsoOfEq_hom K h' _)

/-- shift maps of the truncations -/
noncomputable def tc (n : ℤ) : ∀ i : ℕ, tX K n i ⟶ tX K (n + 1) (i + 1)
  | 0 => tI K n ≫ (K.XIsoOfEq (by omega : n = n + 1 - (((0 : ℕ) : ℤ) + 1))).hom
  | i + 1 => (K.XIsoOfEq (by omega : n - ((i : ℤ) + 1) = n + 1 - (((i + 1 : ℕ) : ℤ) + 1))).hom

lemma tc_zero (n : ℤ) : tc K n 0 ≫ tD K (n + 1) 0 = 0 := by
  rw [← cancel_mono (tI K (n + 1)), Category.assoc, tD_I, zero_comp]
  change (tI K n ≫ (K.XIsoOfEq _).hom) ≫ _ = 0
  rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
  exact kernel.condition _

lemma tc_comm (n : ℤ) (i : ℕ) : tc K n (i + 1) ≫ tD K (n + 1) (i + 1) = tD K n i ≫ tc K n i := by
  cases i with
  | zero =>
    change (K.XIsoOfEq _).hom ≫ K.d _ _ = tD K n 0 ≫ tI K n ≫ (K.XIsoOfEq _).hom
    exact (HomologicalComplex.XIsoOfEq_hom_comp_d K _ _).trans (dtI K n _ _).symm
  | succ i =>
    change (K.XIsoOfEq _).hom ≫ K.d _ _ = K.d _ _ ≫ (K.XIsoOfEq _).hom
    rw [HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- the shift maps, typed with the complexes -/
noncomputable def tc' (n : ℤ) (i : ℕ) : (tr K n).X i ⟶ (tr K (n + 1)).X (i + 1) := tc K n i

lemma tc'_zero (n : ℤ) : tc' K n 0 ≫ (tr K (n + 1)).d 1 0 = 0 := by
  rw [tr_d]
  exact tc_zero K n

lemma tc'_comm (n : ℤ) (i : ℕ) : tc' K n (i + 1) ≫ (tr K (n + 1)).d (i + 2) (i + 1) = (tr K n).d (i + 1) i ≫ tc' K n i := by
  rw [tr_d, tr_d]
  exact tc_comm K n i

lemma tc_ker (n : ℤ) {Z : C} (g : Z ⟶ tX K (n + 1) 1) (hg : g ≫ tD K (n + 1) 0 = 0) : ∃ r : Z ⟶ tX K n 0, r ≫ tc K n 0 = g := by
  let g' : Z ⟶ K.X (n + 1 - (((0 : ℕ) : ℤ) + 1)) := g
  let q := K.XIsoOfEq (by omega : n = n + 1 - (((0 : ℕ) : ℤ) + 1))
  have h1 : g' ≫ K.d (n + 1 - (((0 : ℕ) : ℤ) + 1)) (n + 1) = 0 := by
    rw [← tD_I]
    exact (Category.assoc _ _ _).symm.trans ((hg =≫ tI K (n + 1)).trans zero_comp)
  have h2 : (g' ≫ q.inv) ≫ K.d n (n + 1) = 0 := by
    rw [Category.assoc, HomologicalComplex.XIsoOfEq_inv_comp_d, h1]
  let r : Z ⟶ tX K n 0 := kernel.lift (K.d n (n + 1)) (g' ≫ q.inv) h2
  have hr : r ≫ tI K n = g' ≫ q.inv := kernel.lift_ι _ _ _
  refine ⟨r, ?_⟩
  change r ≫ tI K n ≫ q.hom = g'
  rw [← Category.assoc, hr, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- the spectrum of truncations -/
noncomputable def spec : OmegaSpectrum C where
  obj := tr K
  str n := mkStr (tc' K n) (tc'_zero K n) (tc'_comm K n)
  isIso_str n := by
    have hk : kernel.ι ((tr K (n + 1)).d 1 0) ≫ tD K (n + 1) 0 = 0 := by
      rw [← tr_d]
      exact kernel.condition _
    obtain ⟨r, hr⟩ := tc_ker K n _ hk
    refine mkStr_iso _ _ _ (fun i => ?_) ?_ r hr
    · change IsIso (K.XIsoOfEq _).hom
      infer_instance
    · change Mono (tI K n ≫ (K.XIsoOfEq _).hom)
      exact mono_comp _ _

lemma spec_shift (n : ℤ) (i : ℕ) : (spec K).shift n i = tc K n i := strF_incl (tc' K n) (tc'_zero K n) i

/-- the isomorphism with the original complex -/
noncomputable def specIso : cplx (spec K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun n => K.XIsoOfEq (by omega : n + 1 - (((0 : ℕ) : ℤ) + 1) = n)) (by
    rintro n _ rfl
    rw [cplx_d, cplxD, spec_shift]
    have hd : ((spec K).obj (n + 1)).d 1 0 = tD K (n + 1) 0 := tr_d K (n + 1) 0
    rw [hd]
    change _ ≫ _ = (tD K (n + 1) 0 ≫ tI K (n + 1) ≫ (K.XIsoOfEq _).hom) ≫ (K.XIsoOfEq _).hom
    exact (HomologicalComplex.XIsoOfEq_hom_comp_d K _ _).trans (dtI2 K (n + 1) _ _ _ _).symm)
end ess

lemma essSurj : (toComplex (C := C)).EssSurj := ⟨fun K => ⟨spec K, ⟨specIso K⟩⟩⟩

noncomputable def hom_coker (S : ShortComplex C) {K : C} (i : K ⟶ S.X₂) (_ : Mono i) (wi : i ≫ S.g = 0) (hl : ∀ {Z : C} (g : Z ⟶ S.X₂), g ≫ S.g = 0 → ∃ l : Z ⟶ K, l ≫ i = g)
    (f' : S.X₁ ⟶ K) (hf : f' ≫ i = S.f) : S.homology ≅ cokernel f' :=
  let hi := KernelFork.IsLimit.ofι' i wi (fun g hg => ⟨_, (hl g hg).choose_spec⟩)
  have e : hi.lift (KernelFork.ofι S.f S.zero) = f' := by
    rw [← cancel_mono i, hf]
    exact hi.fac _ .zero
  ShortComplex.LeftHomologyData.homologyIso ⟨K, _, i, cokernel.π f', wi, hi, by rw [e, cokernel.condition],
    CokernelCofork.IsColimit.ofπ' _ _ fun g hg => ⟨cokernel.desc f' g (by rw [← e]; exact hg), cokernel.π_desc _ _ _⟩⟩

noncomputable def chain_zero (K : ChainComplex C ℕ) : K.homology 0 ≅ cokernel (K.d 1 0) :=
  K.isoHomologyι₀ ≪≫ (K.opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso (colimit.isColimit _)

lemma cplx_homology (E : OmegaSpectrum C) (n : ℤ) : Nonempty ((cplx E).homology n ≅ (E.obj n).homology 0) := by
  obtain ⟨m, rfl⟩ := succ_form n
  have hg : ((cplx E).sc' m (m + 1) (m + 1 + 1)).g = cplxD E (m + 1) := cplx_d E (m + 1)
  exact ⟨(cplx E).homologyIsoSc' m (m + 1) (m + 1 + 1) (by simp) (by simp) ≪≫ hom_coker ((cplx E).sc' m (m + 1) (m + 1 + 1)) (E.shift (m + 1) 0) (shift_mono _ _ _) (by
      rw [hg]
      show E.shift (m + 1) 0 ≫ cplxD E (m + 1) = 0
      rw [cplxD, ← Category.assoc, shift_zero E, zero_comp]) (fun g h => by
      rw [hg] at h
      exact klift E (m + 1) g (zero_of_comp_mono (E.shift _ 0) ((Category.assoc _ _ _).trans h))) ((E.obj (m + 1)).d 1 0) (cplx_d E m).symm ≪≫ (chain_zero _).symm⟩

lemma loop_homology (E : OmegaSpectrum C) (n : ℤ) (i : ℕ) : Nonempty ((E.obj n).homology i ≅ (E.obj (n + 1)).homology (i + 1)) := by
  cases i with
  | zero =>
    exact ⟨chain_zero (E.obj n) ≪≫ (cokernelEpiComp (inv (E.shift n 1)) ((E.obj n).d 1 0)).symm ≪≫
      (hom_coker ((E.obj (n + 1)).sc' 2 1 0) (E.shift n 0) (shift_mono _ _ _) (shift_zero E n) (klift E n) _
      (show (inv (E.shift n 1) ≫ (E.obj n).d 1 0) ≫ E.shift n 0 = (E.obj (n + 1)).d 2 1 by rw [Category.assoc, ← shift_d E, IsIso.inv_hom_id_assoc])).symm ≪≫
      ((E.obj (n + 1)).homologyIsoSc' 2 1 0 (by simp) (by simp)).symm⟩
  | succ i =>
    let φ : (E.obj n).sc' (i + 2) (i + 1) i ⟶ (E.obj (n + 1)).sc' (i + 3) (i + 2) (i + 1) :=
      ⟨E.shift n (i + 2), E.shift n (i + 1), E.shift n i, shift_d E n (i + 1), shift_d E n i⟩
    have : Epi φ.τ₁ := inferInstanceAs (Epi (E.shift n (i + 1 + 1)))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (E.shift n (i + 1)))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (E.shift n i))
    have := (ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ).isIso'
    exact ⟨(E.obj n).homologyIsoSc' (i + 2) (i + 1) i (by simp) (by simp) ≪≫ asIso (ShortComplex.homologyMap φ) ≪≫
      ((E.obj (n + 1)).homologyIsoSc' (i + 3) (i + 2) (i + 1) (by simp) (by simp)).symm⟩
end Aux356386

open OMA.S_mo_356386 Aux356386 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_356386.main :=
  fun C _ _ => ⟨⟨faithful, full, essSurj⟩, cplx_homology, loop_homology⟩
