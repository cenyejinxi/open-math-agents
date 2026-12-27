import OMAReductions.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy
-- Adapted from OpenAI, openai/math revision 3344da59991ed94f9ba711217b29c1d760badfa6.
-- Distributed under Apache-2.0. License: https://www.apache.org/licenses/LICENSE-2.0.

namespace OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Topology

variable {A B Z : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

def pushC (f : C(A, B)) (μ : ProbabilityMeasure A) : ProbabilityMeasure B :=
  μ.map f.continuous.aemeasurable

lemma pushC_comp (f : C(A, B)) (g : C(B, Z)) (μ : ProbabilityMeasure A) :
    pushC g (pushC f μ) = pushC (g.comp f) μ :=
  Subtype.ext (Measure.map_map g.continuous.measurable f.continuous.measurable)

lemma pushC_pi {J : Type*} [Fintype J] [SecondCountableTopology A] [SecondCountableTopology B]
    (f : C(A, B)) (ν : ProbabilityMeasure A) :
    pushC (.piMap fun _ : J => f) (.pi fun _ => ν) = .pi fun _ => pushC f ν :=
  Subtype.ext (Measure.pi_map_pi fun _ => f.continuous.aemeasurable)

lemma cPt (f : C(A, B)) {x : ProbabilityMeasure A} {g : ℕ → ProbabilityMeasure A} {l : Filter ℕ}
    (h : Tendsto g l (𝓝 x)) : Tendsto (fun b => pushC f (g b)) l (𝓝 (pushC f x)) :=
  ((ProbabilityMeasure.continuous_map f.continuous).tendsto x).comp h

variable {I X : Type} [Fintype I] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  (T : X ≃ₜ X) (d : ℕ → I → ℕ) (U : Ultrafilter ℕ) (μ : ProbabilityMeasure X)

lemma rect [SecondCountableTopology A] (ρ : ℕ → ProbabilityMeasure (I → A))
    (ν : I → ProbabilityMeasure A)
    (h : ∀ s : I → Set A, (∀ i, MeasurableSet (s i)) →
      Tendsto (fun n => (ρ n : Measure (I → A)) (Set.pi Set.univ s)) atTop
        (𝓝 (∏ i, (ν i : Measure A) (s i)))) :
    Tendsto ρ atTop (𝓝 (.pi ν)) := by
  apply isPiSystem_pi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨s, hs, rfl⟩
    exact .univ_pi fun i => hs i trivial
  · intro u hu x hx
    obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp hu x hx
    exact ⟨Set.pi Set.univ s, ⟨s, fun i _ => (hs i).1.measurableSet, rfl⟩,
      set_pi_mem_nhds Set.finite_univ fun i _ => (hs i).1.mem_nhds (hs i).2, hsub⟩
  · rintro _ ⟨s, hs, rfl⟩
    have := h s fun i => hs i trivial
    rw [← Measure.pi_pi] at this
    exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp this

abbrev Arr (I X : Type) (n : ℕ) := (Fin n → I) → X

def amap (k n : ℕ) : C(Arr I X n, Arr I X n) := ⟨fun y v => (T^[k]) (y v), by fun_prop⟩

def plane (n : ℕ) (a : Fin (n + 1)) (i : I) : C(Arr I X (n + 1), Arr I X n) :=
  ⟨fun y v => y (a.insertNth i v), by fun_prop⟩

def planes (n : ℕ) (J : Finset I) : C(Arr I X (n + 1), J → Arr I X n) :=
  .pi fun j => plane n (Fin.last n) j

def FD (k : I → ℕ) (n : ℕ) : C(Arr I X n, Arr I X (n + 1)) :=
  ⟨fun y v => (T^[k (v 0)]) (y fun j => v j.succ), by fun_prop⟩

def L : (n : ℕ) → ProbabilityMeasure (Arr I X n)
  | 0 => pushC (.constPi _) μ
  | n+1 => (U.map fun b => pushC (FD T (d b) n) (L n)).lim

lemma Lt (n : ℕ) :
    Tendsto (fun b => pushC (FD T (d b) n) (L T d U μ n)) U (𝓝 (L T d U μ (n+1))) :=
  (U.map _).le_nhds_lim

lemma key [T2Space (ProbabilityMeasure B)] (n : ℕ) (f : C(Arr I X (n+1), B))
    {G : ℕ → ProbabilityMeasure B} {ν : ProbabilityMeasure B}
    (hG : ∀ b, pushC (f.comp (FD T (d b) n)) (L T d U μ n) = G b) (h : Tendsto G U (𝓝 ν)) :
    pushC f (L T d U μ (n+1)) = ν :=
  tendsto_nhds_unique ((cPt f (Lt T d U μ n)).congr fun b => (pushC_comp _ _ _).trans (hG b)) h

lemma cA (k : ℕ) (j : I → ℕ) (n : ℕ) :
    (amap T k (n+1)).comp (FD T j n) = (FD T j n).comp (amap T k n) :=
  ContinuousMap.ext fun y => funext fun v => Function.Commute.iterate_iterate_self T k _ _

lemma pl0 (j : I → ℕ) (n : ℕ) (i : I) : (plane n 0 i).comp (FD T j n) = amap T (j i) n := by
  ext
  simp [plane, FD, amap, Fin.insertNth_zero']

lemma plS (j : I → ℕ) (n : ℕ) (a : Fin (n+1)) (i : I) :
    (plane (n+1) a.succ i).comp (FD T j (n+1)) = (FD T j n).comp (plane n a i) := by
  ext y v
  rw [← Fin.cons_self_tail v]
  simp only [ContinuousMap.comp_apply, plane, FD, ContinuousMap.coe_mk, Fin.insertNth_succ_cons,
    Fin.cons_zero, Fin.cons_succ]

lemma plsS (j : I → ℕ) (n : ℕ) (J : Finset I) :
    (planes (n+1) J).comp (FD T j (n+1)) =
      (ContinuousMap.piMap fun _ : J => FD T j n).comp (planes n J) :=
  ContinuousMap.ext fun y => funext fun k => DFunLike.congr_fun (plS T j n (Fin.last n) k) y

lemma ainv (hμ : MeasurePreserving T μ μ) (k n : ℕ) :
    pushC (amap T k n) (L T d U μ n) = L T d U μ n := by
  induction n with
  | zero =>
    rw [L, pushC_comp]
    conv_rhs => rw [← show pushC ⟨_, T.continuous.iterate k⟩ μ = μ from
      Subtype.ext (hμ.iterate k).map_eq, pushC_comp]
    rfl
  | succ n ih => exact key T d U μ n _ (fun b => by rw [cA, ← pushC_comp, ih]) (Lt T d U μ n)

lemma cons0 (hμ : MeasurePreserving T μ μ) (n : ℕ) (i : I) :
    pushC (plane n 0 i) (L T d U μ (n+1)) = L T d U μ n :=
  key T d U μ n _ (fun b => by rw [pl0, ainv T d U μ hμ]) tendsto_const_nhds

lemma lcons (hμ : MeasurePreserving T μ μ) (n : ℕ) (a : Fin (n+1)) (i : I) :
    pushC (plane n a i) (L T d U μ (n+1)) = L T d U μ n := by
  induction n with
  | zero => exact Fin.cases (cons0 T d U μ hμ 0 i) (fun a => a.elim0) a
  | succ n ih =>
    exact Fin.cases (cons0 T d U μ hμ _ i)
      (fun a => key T d U μ _ _ (fun b => by rw [plS, ← pushC_comp, ih]) (Lt T d U μ n)) a

lemma proper (J : Finset I) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : ∀ s : J → Set X, (∀ j, MeasurableSet (s j)) → Tendsto
      (fun b => (μ : Measure X) (⋂ j : J, (T^[d b j]) ⁻¹' s j)) atTop
      (𝓝 (∏ j : J, (μ : Measure X) (s j)))) (n : ℕ) :
    pushC (planes n J) (L T d U μ (n+1)) = .pi fun _ : J => L T d U μ n := by
  induction n with
  | zero =>
    refine key T d U μ 0 _ (fun _ => rfl) (Tendsto.mono_left ?_ hU)
    have hρ := rect (fun b => pushC ⟨fun x (j : J) => (T^[d b j]) x, by fun_prop⟩ μ) (fun _ => μ)
      fun s hs => by
        convert hr s hs using 1
        ext b
        exact (Measure.map_apply (map_continuous _).measurable (.univ_pi hs)).trans
          (congrArg _ (by ext; simp))
    rw [L, ← pushC_pi]
    exact (cPt _ hρ).congr fun b => by rw [pushC_comp, pushC_comp]; rfl
  | succ n ih =>
    exact key T d U μ _ _ (fun b => by rw [plsS, ← pushC_comp, ih]; exact pushC_pi _ _)
      ((ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun _ => Lt T d U μ n))

lemma corr (f : I → C(X, ℝ)) (δ : ℝ)
    (hc : ∀ b, δ ≤ ∫ x, ∏ i, f i ((T^[d b i]) x) ∂(μ : Measure X)) :
    δ ≤ ∫ y, ∏ i, f i (y fun _ => i) ∂(L T d U μ 1 : Measure (Arr I X 1)) := by
  let F : C(Arr I X 1, ℝ) := ⟨fun y => ∏ i, f i (y fun _ => i), by fun_prop⟩
  refine ge_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp
    (Lt T d U μ 0)) (.of_forall fun b => ?_)
  show δ ≤ ∫ y, F y ∂(pushC (FD T (d b) 0) (pushC (.constPi _) μ) : Measure _)
  rw [pushC_comp]
  exact (hc b).trans_eq (integral_map (map_continuous ((FD T (d b) 0).comp (.constPi _))).aemeasurable
    F.continuous.measurable.aestronglyMeasurable).symm

theorem sol : H1 := by
  intro I _ _ X _ _ _ _ _ _ _ T d μ hT hrect f δ hδ
  exact ⟨L T d (.of atTop) μ, ⟨by
      change Measure.map _ (Measure.map _ (μ : Measure X)) = _
      rw [Measure.map_map (measurable_pi_apply _) (map_continuous _).measurable]
      exact Measure.map_id,
    fun n => ⟨(map_continuous (amap T 1 n)).measurable, congrArg Subtype.val (ainv T d _ μ hT 1 n)⟩,
    fun n a i => congrArg Subtype.val (lcons T d _ μ hT n a i),
    fun n J hJ => congrArg Subtype.val (proper T d _ μ J (Ultrafilter.of_le atTop) (hrect J hJ) n)⟩,
    corr T d _ μ f δ hδ⟩

end
end OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1.sol
