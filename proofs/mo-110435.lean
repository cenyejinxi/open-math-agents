import OMAStatements.S_mo_110435

namespace OMA.S_mo_110435

open CategoryTheory CategoryTheory.Limits

lemma pointwise {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (f : X ⥤ Y) (C : Type 1)
    [Category.{0} C] [HasFiniteColimits C] [Finite X] [∀ a b : X, Finite (a ⟶ b)]
    [∀ a b : Y, Finite (a ⟶ b)] (A : X ⥤ C) : f.HasPointwiseLeftKanExtension A := by
  intro y
  have : Finite (CostructuredArrow f y) :=
    .of_surjective (fun p : Σ x, (f.obj x ⟶ y) => CostructuredArrow.mk p.2) fun a => ⟨⟨_, a.hom⟩, rfl⟩
  have (a b : CostructuredArrow f y) : Finite (a ⟶ b) :=
    .of_injective _ (CostructuredArrow.proj f y).map_injective
  let : FinCategory (CostructuredArrow f y) := ⟨.ofFinite _, fun _ _ => .ofFinite _⟩
  infer_instance

section weights
variable (K : Type) [Field K] [CharZero K] {X : Type} [Groupoid.{0} X] [Fintype X]
  [∀ a b : X, Fintype (a ⟶ b)]

/-- One over the number of arrows out of x. -/
noncomputable def wt (x : X) : K := (Fintype.card (Σ z : X, (x ⟶ z)) : K)⁻¹

lemma wt_eq {x x' : X} (γ : x ⟶ x') : wt K x = wt K x' := by
  unfold wt
  congr 2
  exact Fintype.card_congr (.sigmaCongrRight fun _ => (asIso γ).homFromEquiv)

lemma sum_out {V : Type} [AddCommGroup V] [Module K V] (x : X) (v : V) :
    ∑ z : X, ∑ _γ : x ⟶ z, wt K z • v = v := by
  have : Nonempty (Σ z, x ⟶ z) := ⟨⟨x, 𝟙 x⟩⟩
  rw [← Fintype.sum_sigma', Fintype.sum_congr _ _ fun p : Σ z, x ⟶ z =>
    congrArg (· • v) (wt_eq K p.2).symm, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, wt, mul_inv_cancel₀, one_smul]
  exact_mod_cast Fintype.card_ne_zero

lemma sum_in {V : Type} [AddCommGroup V] [Module K V] (x : X) (v : V) :
    ∑ z : X, ∑ _γ : z ⟶ x, wt K z • v = v := by
  refine Eq.trans ?_ (sum_out K x v)
  exact Finset.sum_congr rfl fun z _ => Fintype.sum_equiv Groupoid.invEquiv _ _ fun _ => rfl

end weights

section main
variable {K : Type} [Field K] [CharZero K] {C : Type 1} [Category.{0} C] [Preadditive C]
  [Linear K C] {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (f : X ⥤ Y)
  [∀ A : X ⥤ C, f.HasPointwiseLeftKanExtension A]

/-- The unit of the left Kan extension, with its type spelled out. -/
noncomputable def eta (A : X ⥤ C) (x : X) : A.obj x ⟶ (f.lan.obj A).obj (f.obj x) :=
  (f.leftKanExtensionUnit A).app x

lemma eta_nat (A : X ⥤ C) {x x' : X} (γ : x ⟶ x') :
    A.map γ ≫ eta f A x' = eta f A x ≫ (f.lan.obj A).map (f.map γ) :=
  (f.leftKanExtensionUnit A).naturality γ

lemma eta_natA {A A' : X ⥤ C} (φ : A ⟶ A') (x : X) :
    φ.app x ≫ eta f A' x = eta f A x ≫ (f.lan.map φ).app (f.obj x) :=
  congrArg (fun t => t.app x) (f.lanUnit.naturality φ)

/-- The structure maps of the push-forward. -/
noncomputable def io (A : X ⥤ C) (x : X) (y : Y) (u : f.obj x ⟶ y) :
    A.obj x ⟶ (f.lan.obj A).obj y :=
  eta f A x ≫ (f.lan.obj A).map u

lemma io_map (A : X ⥤ C) (x : X) {y y' : Y} (u : f.obj x ⟶ y) (v : y ⟶ y') :
    io f A x y u ≫ (f.lan.obj A).map v = io f A x y' (u ≫ v) := by
  simp [io]

lemma io_pre (A : X ⥤ C) {x x' : X} (γ : x ⟶ x') {y : Y} (u : f.obj x' ⟶ y) :
    A.map γ ≫ io f A x' y u = io f A x y (f.map γ ≫ u) := by
  unfold io
  rw [Functor.map_comp, ← Category.assoc, eta_nat, Category.assoc]

lemma io_nat {A A' : X ⥤ C} (φ : A ⟶ A') (x : X) (y : Y) (u : f.obj x ⟶ y) :
    io f A x y u ≫ (f.lan.map φ).app y = φ.app x ≫ io f A' x y u := by
  unfold io
  rw [Category.assoc, NatTrans.naturality, ← Category.assoc, ← eta_natA, Category.assoc]

lemma io_ext (A : X ⥤ C) {y : Y} {Z : C} {g h : (f.lan.obj A).obj y ⟶ Z}
    (H : ∀ x (u : f.obj x ⟶ y), io f A x y u ≫ g = io f A x y u ≫ h) : g = h :=
  (f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y).hom_ext fun j => H j.left j.hom

lemma io_desc (A : X ⥤ C) {y : Y} {Z : C} (m : ∀ x, (f.obj x ⟶ y) → (A.obj x ⟶ Z))
    (hm : ∀ x x' (γ : x ⟶ x') (u : f.obj x' ⟶ y), A.map γ ≫ m x' u = m x (f.map γ ≫ u)) :
    ∃ d : (f.lan.obj A).obj y ⟶ Z, ∀ x u, io f A x y u ≫ d = m x u := by
  exact ⟨(f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y).desc ⟨Z, ⟨fun j => m j.left j.hom,
    fun i j φ => by
      have h := hm _ _ φ.left j.hom
      rw [CostructuredArrow.w φ] at h
      exact h.trans (Category.comp_id _).symm⟩⟩, fun x u =>
    (f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y).fac _ (CostructuredArrow.mk u)⟩

open Classical in
lemma counit_exists [∀ a b : X, Fintype (a ⟶ b)] (A : X ⥤ C) (x' : X) :
    ∃ d : (f.lan.obj A).obj (f.obj x') ⟶ A.obj x', ∀ x (u : f.obj x ⟶ f.obj x'),
      io f A x _ u ≫ d = ∑ γ : x ⟶ x', if f.map γ = u then A.map γ else 0 := by
  refine io_desc f A _ fun x x₁ δ u => ?_
  rw [Preadditive.comp_sum]
  refine Fintype.sum_equiv (asIso δ).symm.homFromEquiv _ _ fun γ => ?_
  change _ = if f.map (δ ≫ γ) = f.map δ ≫ u then A.map (δ ≫ γ) else 0
  simp only [Functor.map_comp, cancel_epi, comp_ite, comp_zero]

variable [Fintype X] [∀ a b : X, Fintype (a ⟶ b)] [∀ a b : Y, Fintype (a ⟶ b)]

/-- Components of the counit. -/
noncomputable def ct (A : X ⥤ C) (x' : X) : (f.lan.obj A).obj (f.obj x') ⟶ A.obj x' :=
  (counit_exists f A x').choose

open Classical in
lemma io_ct (A : X ⥤ C) (x x' : X) (u : f.obj x ⟶ f.obj x') :
    io f A x _ u ≫ ct f A x' = ∑ γ : x ⟶ x', if f.map γ = u then A.map γ else 0 :=
  (counit_exists f A x').choose_spec x u

lemma ct_nat (A : X ⥤ C) {x₁ x₂ : X} (δ : x₁ ⟶ x₂) :
    (f.lan.obj A).map (f.map δ) ≫ ct f A x₂ = ct f A x₁ ≫ A.map δ := by
  classical
  refine io_ext f A fun x u => ?_
  rw [← Category.assoc, io_map, io_ct, ← Category.assoc, io_ct, Preadditive.sum_comp]
  symm
  refine Fintype.sum_equiv (asIso δ).homToEquiv _ _ fun γ => ?_
  change _ = if f.map (γ ≫ δ) = u ≫ f.map δ then A.map (γ ≫ δ) else 0
  simp only [Functor.map_comp, cancel_mono, ite_comp, zero_comp]

/-- The counit as a morphism of local systems. -/
noncomputable def ctN (A : X ⥤ C) : f ⋙ f.lan.obj A ⟶ A where
  app x := ct f A x
  naturality _ _ δ := ct_nat f A δ

lemma ctN_nat {A A' : X ⥤ C} (φ : A ⟶ A') (x' : X) :
    (f.lan.map φ).app (f.obj x') ≫ ct f A' x' = ct f A x' ≫ φ.app x' := by
  classical
  refine io_ext f A fun x u => ?_
  rw [← Category.assoc, io_nat, Category.assoc, io_ct, ← Category.assoc, io_ct,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs
  · exact (φ.naturality γ).symm
  · simp

variable (K) in
/-- Components of the unit: a weighted sum over the homotopy fibre. -/
noncomputable def un (B : Y ⥤ C) (y : Y) : B.obj y ⟶ (f.lan.obj (f ⋙ B)).obj y :=
  ∑ x : X, ∑ u : f.obj x ⟶ y, wt K x • (B.map (Groupoid.inv u) ≫ io f (f ⋙ B) x y u)

lemma un_nat (B : Y ⥤ C) {y y' : Y} (v : y ⟶ y') :
    B.map v ≫ un K f B y' = un K f B y ≫ (f.lan.obj (f ⋙ B)).map v := by
  simp only [un, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (asIso v).homToEquiv _ _ fun u => ?_
  change _ = B.map v ≫ (wt K x • (B.map (Groupoid.inv (u ≫ v)) ≫ io f (f ⋙ B) x y' (u ≫ v)))
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, io_map, ← Category.assoc,
    ← Functor.map_comp]
  congr 3
  simp [Groupoid.inv_eq_inv]

lemma un_natB {B B' : Y ⥤ C} (φ : B ⟶ B') (y : Y) :
    φ.app y ≫ un K f B' y = un K f B y ≫ (f.lan.map (Functor.whiskerLeft f φ)).app y := by
  simp only [un, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, io_nat, ← Category.assoc,
    ← φ.naturality, Category.assoc]
  rfl

lemma tri1 (B : Y ⥤ C) (x' : X) : un K f B (f.obj x') ≫ 𝟙 _ ≫ ct f (f ⋙ B) x' = 𝟙 _ := by
  classical
  unfold un
  rw [Category.id_comp, Preadditive.sum_comp]
  refine Eq.trans ?_ (sum_in K x' (𝟙 (B.obj (f.obj x'))))
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, io_ct, Preadditive.comp_sum,
    Finset.smul_sum, comp_ite, comp_zero, smul_ite_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma tri2 (A : X ⥤ C) (y : Y) :
    un K f (f.lan.obj A) y ≫ 𝟙 _ ≫ (f.lan.map (ctN f A)).app y = 𝟙 _ := by
  classical
  refine io_ext f A fun x u => ?_
  rw [Category.id_comp, Category.comp_id]
  unfold un
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Eq.trans ?_ (sum_out K x (io f A x y u))
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  trans ∑ u₁ : f.obj x₁ ⟶ y, ∑ γ : x ⟶ x₁,
    if u₁ = Groupoid.inv (f.map γ) ≫ u then wt K x₁ • io f A x y u else 0
  · refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, io_nat, ← Category.assoc, io_map]
    change wt K x₁ • (io f A x _ (u ≫ Groupoid.inv u₁) ≫ ct f A x₁ ≫ io f A x₁ y u₁) = _
    rw [← Category.assoc, io_ct, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [Groupoid.inv_eq_inv, IsIso.eq_comp_inv, IsIso.eq_inv_comp]
    split_ifs with h
    · rw [io_pre, h]
    · simp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_ite_eq']
  simp

variable (K) in
/-- Push-forward is right adjoint to pull-back. -/
noncomputable def rightAdj : pull f C ⊣ f.lan :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app B := { app := un K f B, naturality _ _ v := un_nat f B v }
          naturality _ _ φ := by
            ext y
            exact un_natB f φ y }
      counit :=
        { app := ctN f
          naturality _ _ φ := by
            ext x
            exact ctN_nat f φ x }
      left_triangle := by
        ext B x
        exact tri1 f B x
      right_triangle := by
        ext A y
        exact tri2 f A y }

end main

end OMA.S_mo_110435

open CategoryTheory CategoryTheory.Limits OMA.S_mo_110435 in
theorem OMA.solution : type_of% @OMA.S_mo_110435.main := by
  intro K _ _ C _ _ _ _ X _ _ _
  let := Fintype.ofFinite X
  let : ∀ a b : X, Fintype (a ⟶ b) := fun _ _ => .ofFinite _
  refine ⟨fun Y _ _ _ f => ?_, ?_⟩
  · let : ∀ a b : Y, Fintype (a ⟶ b) := fun _ _ => .ofFinite _
    have := pointwise f C
    exact ⟨f.lan, ⟨f.lanAdjunction C⟩, ⟨rightAdj K f⟩, fun A y =>
      ⟨_, ⟨f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y⟩, rfl⟩⟩
  have := pointwise (Functor.star X) C
  have a1 := ((Functor.star.{0,0,0} X).lanAdjunction C).comp Functor.equiv.toAdjunction
  have a2 := Functor.equiv.symm.toAdjunction.comp (rightAdj K (Functor.star X) (C := C))
  exact ⟨_, ⟨a1⟩, ⟨a2⟩, fun A => ⟨⟨_, ⟨.ofCorepresentableBy ⟨a1.homEquiv A _,
    fun g f => a1.homEquiv_naturality_right f g⟩⟩, rfl⟩,
    ⟨coneOfAdj a2 A, ⟨isLimitConeOfAdj a2 A⟩, rfl⟩⟩⟩
