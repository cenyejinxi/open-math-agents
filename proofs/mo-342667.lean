import OMAStatements.S_mo_342667

/-!
# The controlling Lie algebra of deformations of an A-infinity algebra

Source: https://mathoverflow.net/questions/342667
Credit: @Kay0k1
-/

section
open OMA.S_mo_342667

private noncomputable def Hop {k B : Type} [CommRing k] (h : List B → (B →₀ k)) :
    (List B →₀ k) →ₗ[k] (List B →₀ k) := Finsupp.linearCombination k (head h)

private noncomputable def Zz {k B : Type} [CommRing k] (p : B → Bool) (f : List B → (B →₀ k)) :
    (List B → (B →₀ k)) → List B → (List B →₀ k)
  | h, [] => app (h []) (Dw p f [])
  | h, b :: t => app (h []) (Dw p f (b :: t)) + sgn (k := k) p b • Zz p f (fun m => h (b :: m)) t

private noncomputable def Tw {k B : Type} [CommRing k] (p : B → Bool) (f : List B → (B →₀ k)) :
    List B → (List B →₀ k)
  | [] => 0
  | b :: t => sgn (k := k) p b • pre b (Dw p f t)

private noncomputable def Tq {k B : Type} [CommRing k] (p : B → Bool) (f : List B → (B →₀ k)) :
    (List B →₀ k) →ₗ[k] (List B →₀ k) := Finsupp.linearCombination k (Tw p f)

variable {k B : Type} [CommRing k] (p : B → Bool)

private lemma lc_single {α M : Type} [AddCommMonoid M] [Module k M] (v : α → M) (a : α) :
    Finsupp.linearCombination k v (Finsupp.single a 1) = v a := by
  simp

private lemma pre_single (b : B) (w : List B) (c : k) :
    pre b (Finsupp.single w c) = Finsupp.single (b :: w) c := by
  simp [pre, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma app_single (x : B) (c : k) : app (Finsupp.single x c) = c • pre (k := k) x := by
  simp [app]

-- `app v` on a basis word is a change of domain.
private lemma key2 (v : B →₀ k) (m : List B) :
    app v (Finsupp.single m 1) = v.mapDomain (fun x => x :: m) := by
  induction v using Finsupp.induction_linear <;>
    simp [Finsupp.mapDomain_add, app_single, pre_single, *]

private lemma head_add' (g h : List B → (B →₀ k)) (w : List B) :
    head (fun m => g m + h m) w = head g w + head h w := by
  induction w generalizing g h <;> simp [head, *] <;> abel

private lemma head_add (g h : List B → (B →₀ k)) (w : List B) :
    head (g + h) w = head g w + head h w := head_add' g h w

private lemma head_smul' (c : k) (h : List B → (B →₀ k)) (w : List B) :
    head (fun m => c • h m) w = c • head h w := by
  induction w generalizing h <;> simp [head, *, smul_add]

private lemma head_smul (c : k) (h : List B → (B →₀ k)) (w : List B) :
    head (c • h) w = c • head h w := head_smul' c h w

private lemma head_zero (w : List B) : head (fun _ => (0 : B →₀ k)) w = 0 := by
  induction w <;> simp [head, *]

private lemma Hop_pre (h : List B → (B →₀ k)) (b : B) (y : List B →₀ k) :
    Hop h (pre b y) = app (h []) (pre b y) + Hop (fun m => h (b :: m)) y := by
  have e : Hop h ∘ₗ pre b = app (h []) ∘ₗ pre b + Hop (fun m => h (b :: m)) := by
    ext : 2
    simp [Hop, pre_single, head]
  exact LinearMap.congr_fun e y

private lemma Hop_app (h : List B → (B →₀ k)) (v : B →₀ k) (w : List B) :
    Hop h (app v (Finsupp.single w 1)) =
      app (h []) (app v (Finsupp.single w 1)) +
        head (fun m => Finsupp.linearCombination k h (v.mapDomain (fun x => x :: m))) w := by
  induction v using Finsupp.induction_linear with
  | zero => simp [head_zero]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv, Finsupp.mapDomain_add, head_add']
    abel
  | single x c =>
    simp only [app_single, LinearMap.smul_apply, map_smul, pre_single, Hop, head,
      smul_add, Finsupp.mapDomain_single, Finsupp.linearCombination_single, head_smul', one_smul]

private lemma Hop_head (h g : List B → (B →₀ k)) (w : List B) :
    Hop h (head g w) = app (h []) (head g w) +
      head (fun n => Finsupp.linearCombination k h (head g n)) w := by
  induction w generalizing g with
  | nil =>
    simp only [head]
    rw [Hop_app]
    simp only [head, key2]
  | cons b t ih =>
    simp only [head]
    rw [map_add, Hop_app, ih]
    simp only [head, map_add, key2, head_add']
    abel

private lemma comp_nil (h f : List B → (B →₀ k)) :
    comp p h f [] = Finsupp.linearCombination k h (head f []) := by
  simp only [comp, Dw]

private lemma lc_pre (h : List B → (B →₀ k)) (b : B) (y : List B →₀ k) :
    Finsupp.linearCombination k h (pre b y)
      = Finsupp.linearCombination k (fun m => h (b :: m)) y := by
  simp only [pre, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

private lemma comp_cons (h f : List B → (B →₀ k)) (b : B) :
    (fun m => comp p h f (b :: m))
      = (fun m => Finsupp.linearCombination k h (head f (b :: m)))
        + sgn (k := k) p b • comp p (fun m => h (b :: m)) f := by
  funext m
  simp only [comp, Dw, map_add, map_smul, lc_pre, Pi.add_apply, Pi.smul_apply]

private lemma Hop_D (f h : List B → (B →₀ k)) (t : List B) :
    Hop h (Dw p f t) = head (comp p h f) t + Zz p f h t := by
  induction t generalizing h with
  | nil =>
    simp only [Dw, Zz]
    rw [Hop_head]
    simp only [head, comp_nil]
    rw [add_comm]
  | cons b t ih =>
    simp only [Dw, Zz]
    rw [map_add, map_smul, Hop_pre, ih, Hop_head]
    simp only [head, comp_nil, comp_cons, head_add, head_smul, map_add, map_smul, smul_add]
    abel

private lemma Tq_pre (f : List B → (B →₀ k)) (b : B) (y : List B →₀ k) :
    Tq p f (pre b y) = sgn (k := k) p b • pre b (D p f y) := by
  have e : Tq p f ∘ₗ pre b = sgn (k := k) p b • (pre b ∘ₗ D p f) := by
    ext : 2
    simp [Tq, D, pre_single, Tw]
  exact LinearMap.congr_fun e y

private lemma Tq_app (f : List B → (B →₀ k)) (v : B →₀ k) (c : k)
    (hv : ∀ x, v x ≠ 0 → sgn (k := k) p x = c) (y : List B →₀ k) :
    Tq p f (app v y) = c • app v (D p f y) := by
  have e : ∀ z : List B →₀ k, app v z = ∑ x ∈ v.support, v x • pre x z := by
    intro z
    simp only [app, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
  rw [e, e, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [map_smul, Tq_pre, hv x (Finsupp.mem_support_iff.mp hx), smul_comm]

private lemma sgn_sq (b : B) : sgn (k := k) p b * sgn (k := k) p b = 1 := by
  unfold sgn
  split <;> simp

private lemma Tq_head (f g : List B → (B →₀ k)) (c : k)
    (hg : ∀ m x, g m x ≠ 0 → sgn (k := k) p x = c * sg p m) (w : List B) :
    Tq p f (head g w) = c • Zz p f g w := by
  induction w generalizing g c with
  | nil =>
    simp only [head, Zz]
    rw [Tq_app p f (g []) c (by simpa [sg] using hg [])]
    simp only [D, lc_single]
  | cons b t ih =>
    have hg' : ∀ m x, g (b :: m) x ≠ 0 →
        sgn (k := k) p x = (c * sgn (k := k) p b) * sg p m := fun m x hx => by
      rw [hg (b :: m) x hx]
      simp [sg, mul_assoc]
    simp only [head, Zz]
    rw [map_add, Tq_app p f (g []) c (by simpa [sg] using hg []), ih _ _ hg']
    simp only [D, lc_single, smul_add, mul_smul]

private lemma D_split (f : List B → (B →₀ k)) (y : List B →₀ k) :
    D p f y = Hop f y + Tq p f y := by
  have e : D p f = Hop f + Tq p f := by
    ext w : 2
    cases w <;> simp [D, Hop, Tq, Dw, Tw]
  exact LinearMap.congr_fun e y

private lemma Dw_split (f : List B → (B →₀ k)) (w : List B) :
    Dw p f w = head f w + Tw p f w := by
  cases w <;> simp [Dw, Tw]

private lemma square_word (f : List B → (B →₀ k)) (hf : Odd1 p f) (w : List B) :
    D p f (Dw p f w) = head (comp p f f) w + Tq p f (Tw p f w) := by
  rw [D_split, Hop_D]
  conv_lhs => arg 2; rw [Dw_split]
  rw [map_add, Tq_head p f f (-1) (fun m x hx => by rw [hf m x hx, neg_one_mul]), neg_one_smul]
  abel

private lemma square (f : List B → (B →₀ k)) (hf : Odd1 p f) (w : List B) :
    D p f (Dw p f w) = Ew (comp p f f) w := by
  induction w <;> rw [square_word p f hf] <;> simp [Tw, Ew, Tq_pre, smul_smul, sgn_sq, *]

private lemma square_op (f : List B → (B →₀ k)) (hf : Odd1 p f) :
    D p f ∘ₗ D p f = E (comp p f f) := by
  ext w : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, D, E, lc_single]
  exact square p f hf w

private lemma Dw_add (f g : List B → (B →₀ k)) (w : List B) :
    Dw p (f + g) w = Dw p f w + Dw p g w := by
  induction w <;> simp [Dw, head_add, *] <;> abel

private lemma D_add (f g : List B → (B →₀ k)) : D p (f + g) = D p f + D p g := by
  ext : 2
  simp [D, Dw_add]

private lemma comp_add (f g : List B → (B →₀ k)) :
    comp p (f + g) (f + g) = comp p f f + (comp p f g + comp p g f) + comp p g g := by
  have hl : ∀ y, Finsupp.linearCombination k (f + g) y
      = Finsupp.linearCombination k f y + Finsupp.linearCombination k g y := by
    intro y
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  funext w
  simp only [comp, Dw_add, map_add, hl, Pi.add_apply]
  abel

private lemma E_add (f g : List B → (B →₀ k)) : E (f + g) = E f + E g := by
  have h : ∀ w, Ew (f + g) w = Ew f w + Ew g w := fun w => by
    induction w <;> simp [Ew, head_add, *] <;> abel
  ext : 2
  simp [E, h]

-- `E g` vanishes only for `g = 0`: peel off the initial letters one at a time.
private lemma E_eq_zero (g : List B → (B →₀ k)) : E g = 0 ↔ ∀ w, g w = 0 := by
  refine ⟨fun h w => ?_, fun h => by
    ext w : 2
    induction w <;> simp_all [E, Ew, head, head_zero]⟩
  have hE : ∀ w, Ew g w = 0 := fun w => by rw [← lc_single (k := k) (Ew g), ← E, h] <;> rfl
  have hh : ∀ w, head g w = 0 := fun
    | [] => hE []
    | b :: t => by simpa [Ew, hE t] using hE (b :: t)
  have z : ∀ v : B →₀ k, app v (Finsupp.single [] 1) = 0 → v = 0 := fun v h =>
    Finsupp.mapDomain_injective List.singleton_injective (by rw [← key2, h, Finsupp.mapDomain_zero])
  clear h hE
  induction w generalizing g with
  | nil => exact z (g []) (hh [])
  | cons b t ih => exact ih _ fun u => by simpa [head, z (g []) (hh [])] using hh (b :: u)

private lemma odd_add (f g : List B → (B →₀ k)) (hf : Odd1 p f) (hg : Odd1 p g) :
    Odd1 p (f + g) := by
  intro w x hx
  by_cases h : f w x = 0
  · apply hg w x
    intro h'
    apply hx
    simp [h, h']
  · exact hf w x h

private lemma sq_zero (f : List B → (B →₀ k)) (hf : Odd1 p f) :
    D p f ∘ₗ D p f = 0 ↔ ∀ w, comp p f f w = 0 := by
  rw [square_op p f hf, E_eq_zero]

end

theorem OMA.solution : type_of% @OMA.S_mo_342667.main := by
  intro k B _ p
  refine ⟨square_op p, sq_zero p, fun m μ hm hμ hsq => ⟨?_, ?_, fun X => ?_⟩⟩
  · rw [sq_zero p _ (odd_add p m μ hm hμ)]
    simp [comp_add, (sq_zero p m hm).1 hsq]
  · have h := square_op p _ (odd_add p m μ hm hμ)
    rw [comp_add, E_add, E_add, ← square_op p m hm, ← square_op p μ hμ, D_add,
      LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add] at h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · simp [LinearMap.ext_iff] at hsq
    ext
    simp [hsq]
