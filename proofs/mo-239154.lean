import OMAStatements.S_mo_239154

/-!
Source: https://mathoverflow.net/questions/239154
Credit: @Kay0k1

Supercompact cardinals and measurable limits of strongly compact cardinals are strongly compact, with
unboundedly many measurable cardinals below.
-/

namespace OMA.P_mo_239154

open Cardinal OMA.S_mo_239154

universe u

section
variable {A : Type u} {k : Cardinal.{u}} {U : Ultrafilter (Set A)}

/-- Diagonal intersections. -/
lemma diag (hU : NormalFine k U) {p : A → Set A → Prop}
    (h : ∀ a, ∀ᶠ t in (U : Filter (Set A)), p a t) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, p a t := by
  refine (U.em _).resolve_right fun hc => ?_
  push Not at hc
  obtain ⟨f, hf⟩ := hc.choice
  obtain ⟨a, ha⟩ := hU.normal f (hf.mono fun _ h => h.1)
  obtain ⟨t, ⟨-, h1⟩, h2, h3⟩ := (hf.and (ha.and (h a))).exists
  exact h1 (h2 ▸ h3)

/-- Images of a complete ultrafilter are complete. -/
lemma map_complete (hU : NormalFine k U) {X : Type u} (f : Set A → X) :
    CardinalInterFilter ((U.map f : Ultrafilter X) : Filter X) k := by
  refine ⟨fun S hS h => ?_⟩
  have := hU.complete S (fun s t => f t ∈ s.1) hS (fun s => h s.1 s.2)
  exact this.mono fun t ht => Set.mem_sInter.2 fun s hs => ht ⟨s, hs⟩

end

lemma inter_mem {X : Type u} {k : Cardinal.{u}} {W : Ultrafilter X} (hW : CardinalInterFilter (W : Filter X) k)
    {I : Type u} (hI : #I < k) (s : I → Set X) (h : ∀ i, s i ∈ W) : (⋂ i, s i) ∈ W := by
  have := hW.cardinal_sInter_mem (Set.range s) (mk_range_le.trans_lt hI) (by
    rintro _ ⟨i, rfl⟩; exact h i)
  rwa [Set.sInter_range] at this

/-- A cardinal with a nonprincipal complete ultrafilter is a strong limit. -/
lemma strong_limit {k : Cardinal.{u}} (h : Measurable k) (a : Cardinal.{u}) (ha : a < k) : 2 ^ a < k := by
  obtain ⟨h0, X, W, hX, hW, hp⟩ := h
  by_contra hcon
  rw [not_lt, ← hX, ← mk_out a, ← mk_set] at hcon
  obtain ⟨F⟩ := hcon
  have h1 : ∀ i : a.out, ∃ v : Prop, {x | (i ∈ F x) ↔ v} ∈ W := by
    intro i
    by_cases hi : {x | i ∈ F x} ∈ W
    · exact ⟨True, by simpa using hi⟩
    · refine ⟨False, ?_⟩
      have := (Ultrafilter.compl_mem_iff_notMem).2 hi
      simpa [Set.compl_def] using this
  choose v hv using h1
  have h2 := inter_mem hW (by simpa using ha) _ hv
  obtain ⟨x, hx⟩ := W.nonempty_of_mem h2
  refine hp x (Filter.mem_of_superset h2 fun y hy => ?_)
  rw [Set.mem_iInter] at hx hy
  refine F.injective (Set.ext fun i => ?_)
  exact (hy i).trans (hx i).symm

lemma sc_measurable {k : Cardinal.{u}} (h : Supercompact k) : Measurable k := by
  obtain ⟨h0, h⟩ := h
  obtain ⟨U, hU⟩ := h k.out (by simp)
  obtain ⟨f, hf⟩ := (hU.small.mono fun t ht => not_forall.1 fun h' : ∀ a, a ∈ t =>
    ht.ne (by rw [Set.eq_univ_of_forall h', mk_univ, mk_out])).choice
  refine ⟨h0, k.out, U.map f, by simp, map_complete hU f, fun x hx => ?_⟩
  have hx' : ∀ᶠ t in (U : Filter (Set k.out)), f t = x := hx
  obtain ⟨t, h1, h2, h3⟩ := (hx'.and (hf.and (hU.fine x))).exists
  exact h2 (h1 ▸ h3)

lemma measurable_regular {k : Cardinal.{u}} (h : Measurable k) : k.IsRegular := by
  obtain ⟨h0, X, W, hX, hW, hp⟩ := h
  let K : Type u := k.ord.ToType
  have hK : #K = k := by simp [K]
  obtain ⟨e⟩ := Cardinal.eq.1 (hX.trans hK.symm)
  refine ⟨h0.le, ?_⟩
  rw [← Ordinal.cof_toType, Order.le_cof_iff]
  refine fun S hS => not_lt.1 fun hcon => ?_
  have hsm : ∀ s : S, {x | s.1 < e x} ∈ W := by
    intro s
    have hIio : #(Set.Iic s.1) < k := by
      simpa [K] using mk_Iic_lt s.1 (by simp) (by simpa [K] using h0.le)
    have := inter_mem hW hIio (fun b => {e.symm b.1}ᶜ)
        (fun b => Ultrafilter.compl_mem_iff_notMem.2 (hp _))
    refine Filter.mem_of_superset this fun x hx => ?_
    by_contra hx2
    have := (Set.mem_iInter.1 hx) ⟨e x, Set.mem_Iic.2 (not_lt.1 hx2)⟩
    exact this (by simp)
  obtain ⟨x, hx⟩ := W.nonempty_of_mem (inter_mem hW hcon _ hsm)
  obtain ⟨s, hs, hs2⟩ := hS (e x)
  exact absurd ((Set.mem_iInter.1 hx) ⟨s, hs⟩) (not_lt.2 hs2)

lemma sc_strongly {k : Cardinal.{u}} (h : Supercompact k) : StronglyCompact k := by
  refine ⟨h.1, measurable_regular (sc_measurable h), fun S F hF hc => ?_⟩
  -- the index set: the members of F, padded to have size at least k
  let A : Type u := F.sets ⊕ k.out
  obtain ⟨U, hU⟩ := h.2 A (by simp [A])
  have : ∀ t : Set A, ∃ s : S, #t < k → ∀ X : F.sets, Sum.inl X ∈ t → s ∈ X.1 := by
    intro t
    by_cases ht : #t < k
    · have h1 : #{X : F.sets | (Sum.inl X : A) ∈ t} < k := by
        refine lt_of_le_of_lt ?_ ht
        exact mk_preimage_of_injective (Sum.inl : F.sets → A) t Sum.inl_injective
      have h2 : ⋂₀ (Subtype.val '' {X : F.sets | (Sum.inl X : A) ∈ t}) ∈ F :=
        hc.cardinal_sInter_mem _ (mk_image_le.trans_lt h1) (by
          rintro _ ⟨X, _, rfl⟩; exact X.2)
      obtain ⟨s, hs⟩ := Filter.nonempty_of_mem h2
      exact ⟨s, fun _ X hX => hs _ ⟨X, hX, rfl⟩⟩
    · obtain ⟨s, _⟩ := Filter.nonempty_of_mem (f := F) Filter.univ_mem
      exact ⟨s, fun h' => absurd h' ht⟩
  choose f hf using this
  refine ⟨U.map f, fun X hX => ?_, map_complete hU f⟩
  have : ∀ᶠ t in (U : Filter (Set A)), f t ∈ X := by
    filter_upwards [hU.small, hU.fine (Sum.inl ⟨X, hX⟩)] with t h1 h2
    exact hf t h1 ⟨X, hX⟩ h2
  exact this

/-- A family of sets that behaves like a complete nonprincipal ultrafilter gives a measurable cardinal. -/
lemma measurable_of_family {X : Type u} (h0 : ℵ₀ < #X) (G : Set (Set X))
    (h1 : ∀ B, B ∈ G ∨ Bᶜ ∈ G) (h2 : ∀ x : X, {x}ᶜ ∈ G)
    (h3 : ∀ 𝓕 ⊆ G, #𝓕 < #X → (⋂₀ 𝓕).Nonempty) : Measurable #X := by
  have small : ∀ 𝓕 : Set (Set X), #𝓕 < #X → ∀ B, #(insert B 𝓕 : Set (Set X)) < #X := fun 𝓕 h B =>
    mk_insert_le.trans_lt (add_lt_of_lt h0.le h (one_lt_aleph0.trans h0))
  have inter : ∀ 𝓕 ⊆ G, #𝓕 < #X → ⋂₀ 𝓕 ∈ G := by
    intro 𝓕 h h'
    refine (h1 (⋂₀ 𝓕)).resolve_right fun hc => ?_
    obtain ⟨x, hx⟩ := h3 (insert (⋂₀ 𝓕)ᶜ 𝓕) (Set.insert_subset hc h) (small _ h' _)
    rw [Set.sInter_insert] at hx
    exact hx.1 hx.2
  have disj : ∀ B, Bᶜ ∈ G → B ∉ G := by
    intro B hB hB'
    obtain ⟨x, hx⟩ := h3 {B, Bᶜ} (by rintro _ (rfl | rfl) <;> assumption)
      ((Set.toFinite _).lt_aleph0.trans h0)
    simp at hx
  have up : ∀ B ∈ G, ∀ C, B ⊆ C → C ∈ G := by
    intro B hB C hBC
    refine (h1 C).resolve_right fun hc => ?_
    obtain ⟨x, hx⟩ := h3 {B, Cᶜ} (by rintro _ (rfl | rfl) <;> assumption)
      ((Set.toFinite _).lt_aleph0.trans h0)
    simp only [Set.sInter_insert, Set.sInter_singleton] at hx
    exact hx.2 (hBC hx.1)
  let F : Filter X :=
    { sets := G
      univ_sets := by
        have := inter ∅ (Set.empty_subset _) (by simpa using aleph0_pos.trans h0)
        simpa using this
      sets_of_superset := fun {B C} hB hBC => up B hB C hBC
      inter_sets := fun {B C} hB hC => by
        have := inter {B, C} (by rintro _ (rfl | rfl) <;> assumption)
          ((Set.toFinite _).lt_aleph0.trans h0)
        simpa using this }
  have hF : ∀ B, Bᶜ ∉ F ↔ B ∈ F := fun B =>
    ⟨fun h => (h1 B).resolve_right h, fun h h' => disj B h' h⟩
  refine ⟨h0, X, Ultrafilter.ofComplNotMemIff F hF, rfl, ⟨fun 𝓕 h h' => ?_⟩, fun x hx => ?_⟩
  · exact inter 𝓕 h' h
  · exact disj {x} (h2 x) hx

lemma iio {k : Cardinal.{u}} (x : k.ord.ToType) : #(Set.Iio x) < k := by
  simpa using mk_Iio_lt x (by simp)

/-- A point of `k.ord.ToType` with exactly `c` predecessors. -/
lemma enumK {k c : Cardinal.{u}} (h : c < k) : ∃ b : k.ord.ToType, #(Set.Iio b) = c := by
  have h' : c.ord < Ordinal.type (α := k.ord.ToType) (· < ·) := by simpa using h
  have := Ordinal.card_typein (α := k.ord.ToType) (r := (· < ·)) (Ordinal.enum _ ⟨_, h'⟩)
  rw [Ordinal.typein_enum, card_ord] at this
  exact ⟨_, this.symm⟩

section
variable {k : Cardinal.{u}}

/-- The key step: some measurable cardinal lies between a and k. -/
lemma reflect (h : Supercompact k) (a : Cardinal.{u}) (ha : a < k) (ha0 : ℵ₀ < a) :
    ∃ m, a ≤ m ∧ m < k ∧ Measurable m := by
  let K : Type u := k.ord.ToType
  have hK : #K = k := by simp [K]
  obtain ⟨_, K0, W0, hK0, hW0, hp0⟩ := sc_measurable h
  obtain ⟨eK⟩ := Cardinal.eq.1 (hK0.trans hK.symm)
  let W : Ultrafilter K := W0.map eK
  have hW : CardinalInterFilter (W : Filter K) k :=
    inferInstanceAs (CardinalInterFilter (Filter.map eK W0) k)
  have hp : ∀ x : K, {x}ᶜ ∈ W := fun x => Ultrafilter.compl_mem_iff_notMem.2 fun hx =>
    hp0 (eK.symm x) (Filter.mem_of_superset (show eK ⁻¹' {x} ∈ W0 from hx)
      fun y (hy : eK y = x) => by simp [← hy])
  let A : Type u := K ⊕ Set K
  obtain ⟨U, hU⟩ := h.2 A (by simp [A, hK])
  let r : Set A → Set K := fun t => {x | Sum.inl x ∈ t}
  have hrsmall : ∀ᶠ t in (U : Filter (Set A)), #(r t) < k :=
    hU.small.mono fun t => (mk_preimage_of_injective _ t Sum.inl_injective).trans_lt
  -- every subset of the trace is the trace of a set with a name in t
  have hguess : ∀ᶠ t in (U : Filter (Set A)), ∀ B : Set K, ∃ X : Set K, Sum.inr X ∈ t ∧
      ∀ x ∈ r t, (x ∈ B ↔ x ∈ X) := by
    refine (U.em _).resolve_right fun hcon => ?_
    simp only [not_forall] at hcon
    obtain ⟨B, hB⟩ := hcon.choice
    let X : Set K := {x | ∀ᶠ t in (U : Filter (Set A)), x ∈ B t}
    have hd := diag hU (p := fun a t => Sum.elim (fun x => x ∈ B t ↔ x ∈ X) (fun _ => True) a) (by
      rintro (x | _)
      · exact (U.em (x ∈ B ·)).elim (fun hx => hx.mono fun _ h => iff_of_true h hx)
          fun hx => hx.mono fun _ h => iff_of_false h (Ultrafilter.eventually_not.1 hx)
      · exact .of_forall fun _ => trivial)
    obtain ⟨t, h1, h2, h3⟩ := (hB.and (hd.and (hU.fine (Sum.inr X)))).exists
    exact h1 ⟨X, h3, fun x hx => h2 (Sum.inl x) hx⟩
  -- small families of measure one sets with names in t have a common point in the trace
  have hcompl : ∀ᶠ t in (U : Filter (Set A)), ∀ 𝓕 : Set (Set K), (∀ X ∈ 𝓕, X ∈ W ∧ Sum.inr X ∈ t) →
      #𝓕 < #(r t) → ∃ x ∈ r t, ∀ X ∈ 𝓕, x ∈ X := by
    refine (U.em _).resolve_right fun hcon => ?_
    have : ∀ᶠ t in (U : Filter (Set A)), ∃ b : K, ∃ g : K → Set K, b ∈ r t ∧
        (∀ x, g x ∈ W ∧ Sum.inr (g x) ∈ t) ∧ ∀ x ∈ r t, ∃ y < b, x ∉ g y := by
      filter_upwards [hcon, hrsmall, hU.fine (Sum.inr Set.univ)] with t h1 h2 h3
      push Not at h1
      obtain ⟨𝓕, hF1, hF2, hF3⟩ := h1
      obtain ⟨b0, hb0⟩ := enumK (hF2.trans h2)
      -- a point b of the trace with at least as many predecessors as the family has members
      obtain ⟨b, hb1, ⟨e⟩⟩ : ∃ b ∈ r t, #𝓕 ≤ #(Set.Iio b) := by
        by_contra! hc
        exact hF2.not_ge (hb0 ▸ mk_le_mk_of_subset fun x hx => not_le.1 fun h =>
          (hc x hx).not_ge (hb0 ▸ mk_le_mk_of_subset (Set.Iio_subset_Iio h)))
      classical
      refine ⟨b, fun x => if hx : ∃ X : 𝓕, (e X).1 = x then hx.choose.1 else Set.univ, hb1,
        fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        split_ifs with hx
        · exact hF1 _ hx.choose.2
        · exact ⟨Filter.univ_mem, h3⟩
      · obtain ⟨X, hX, hX2⟩ := hF3 x hx
        refine ⟨(e ⟨X, hX⟩).1, (e ⟨X, hX⟩).2, ?_⟩
        have hx : ∃ Y : 𝓕, (e Y).1 = (e ⟨X, hX⟩).1 := ⟨_, rfl⟩
        dsimp only
        rwa [dif_pos hx, e.injective (Subtype.ext hx.choose_spec)]
    obtain ⟨b, hb⟩ := this.choice
    obtain ⟨g, hg⟩ := hb.choice
    obtain ⟨b1, hb1⟩ := hU.normal (fun t => Sum.inl (b t)) (hg.mono fun t ht => ht.1)
    choose X hX using fun y => hU.normal (fun t => Sum.inr (g t y)) (hg.mono fun t ht => (ht.2.1 y).2)
    obtain ⟨t0, rfl⟩ := hb1.exists
    have hall := (hg.and hb1).and (hU.complete (Set.Iio (b t0))
      (fun y t => (Sum.inr (g t y.1) : A) = X y.1) (iio _) fun y => hX y.1)
    obtain ⟨t1, ⟨ht1, -⟩, ht1X⟩ := hall.exists
    obtain ⟨x, hx⟩ := W.nonempty_of_mem
      (inter_mem hW (iio (b t0)) (fun y => g t1 y.1) fun y => (ht1.2.1 y.1).1)
    obtain ⟨t2, ⟨⟨ht2, ht2b⟩, ht2X⟩, hx2⟩ := (hall.and (hU.fine (Sum.inl x))).exists
    obtain ⟨y, hy, hy2⟩ := ht2.2.2 x hx2
    rw [Sum.inl_injective ht2b] at hy
    exact hy2 (Sum.inr_injective ((ht2X ⟨y, hy⟩).trans (ht1X ⟨y, hy⟩).symm) ▸
      Set.mem_iInter.1 hx ⟨y, hy⟩)
  -- names of complements of points of the trace and of named sets are in t
  have hc := diag hU (p := fun a t => (Sum.inr (Sum.elim (fun x => {x}ᶜ) compl a) : A) ∈ t)
    fun _ => hU.fine _
  obtain ⟨B, hB⟩ := (le_mk_iff_exists_set (α := K) (c := a)).1 (hK ▸ ha.le)
  obtain ⟨t, h1, h2, h3, h4, h6⟩ := (hrsmall.and (hguess.and (hcompl.and (hc.and
    (hU.complete B (fun b t => (Sum.inl b.1 : A) ∈ t) (hB ▸ ha) fun _ => hU.fine _))))).exists
  have hle : a ≤ #(r t) := hB ▸ mk_le_mk_of_subset fun b hb => h6 ⟨b, hb⟩
  refine ⟨#(r t), hle, h1, measurable_of_family (ha0.trans_le hle)
    {B | ∃ X : Set K, X ∈ W ∧ Sum.inr X ∈ t ∧ B = {x | x.1 ∈ X}} ?_ ?_ ?_⟩
  · intro C
    obtain ⟨X, hX, hX2⟩ := h2 (Subtype.val '' C)
    have hC : C = {x : r t | x.1 ∈ X} := by
      ext x
      have := hX2 x.1 x.2
      simpa using this
    rcases W.mem_or_compl_mem X with hw | hw
    · exact Or.inl ⟨X, hw, hX, hC⟩
    · refine Or.inr ⟨Xᶜ, hw, h4 (Sum.inr X) hX, ?_⟩
      rw [hC]; rfl
  · intro x
    refine ⟨{x.1}ᶜ, hp _, h4 (Sum.inl x.1) x.2, ?_⟩
    ext y
    simp [Subtype.ext_iff]
  · intro 𝓕 hF hF2
    have : ∀ C : 𝓕, ∃ X : Set K, X ∈ W ∧ Sum.inr X ∈ t ∧ C.1 = {x | x.1 ∈ X} := fun C => hF C.2
    choose X hX using this
    obtain ⟨x, hx, hx2⟩ := h3 (Set.range X) (by
      rintro _ ⟨C, rfl⟩; exact ⟨(hX C).1, (hX C).2.1⟩) (mk_range_le.trans_lt hF2)
    refine ⟨⟨x, hx⟩, fun C hC => ?_⟩
    have := (hX ⟨C, hC⟩).2.2
    simp only at this
    rw [this]
    exact hx2 _ ⟨_, rfl⟩

end

lemma unbounded_of_sc {k : Cardinal.{u}} (h : Supercompact k) : UnboundedBelow Measurable k := by
  intro a ha
  have h1 : 2 ^ max a ℵ₀ < k := strong_limit (sc_measurable h) _ (max_lt ha h.1)
  have h2 : max a ℵ₀ < 2 ^ max a ℵ₀ := cantor _
  obtain ⟨m, h3, h4, h5⟩ := reflect h _ h1 ((le_max_right _ _).trans_lt h2)
  exact ⟨m, ((le_max_left _ _).trans_lt h2).trans_le h3, h4, h5⟩

/-- A strongly compact cardinal is measurable. -/
lemma strongly_measurable {k : Cardinal.{u}} (h : StronglyCompact k) : Measurable k := by
  have hr := h.2.1
  let K : Type u := k.out
  have hK : #K = k := by simp [K]
  let F : Filter K := Filter.cocardinal K hr
  have hF : F.NeBot := ⟨fun h0 => by
    have h1 : (∅ : Set K) ∈ F := h0 ▸ Filter.mem_bot
    rw [Filter.mem_cocardinal, Set.compl_empty, mk_univ, hK] at h1
    exact lt_irrefl _ h1⟩
  obtain ⟨U, hU, hU2⟩ := h.2.2 K F hF inferInstance
  refine ⟨h.1, K, U, hK, hU2, fun x hx => ?_⟩
  exact Ultrafilter.compl_mem_iff_notMem.1 (hU (Filter.eventually_cocardinal_ne x) : {x}ᶜ ∈ U) hx

lemma menas {k : Cardinal.{u}} (h : Measurable k) (hu : UnboundedBelow StronglyCompact k) :
    StronglyCompact k := by
  refine ⟨h.1, measurable_regular h, fun S F hF hc => ?_⟩
  obtain ⟨h0, X, W, hX, hW, hp⟩ := h
  -- index the cardinals below k by the points of X
  let K : Type u := k.ord.ToType
  have hK : #K = k := by simp [K]
  obtain ⟨e⟩ := Cardinal.eq.1 (hX.trans hK.symm)
  choose m hm using fun x : X => hu _ (iio (e x))
  choose V hV hV2 using fun x => (hm x).2.2.2.2 S F hF (.of_cardinalInterFilter_of_lt F (hm x).2.1)
  -- almost all x have many predecessors
  have hlarge : ∀ c < k, ∀ᶠ x in (W : Filter X), c ≤ #(Set.Iio (e x)) := fun c hck => by
    obtain ⟨b0, hb0⟩ := enumK hck
    have : ∀ᶠ x in (W : Filter X), e x ∉ Set.Iio b0 := Filter.mem_of_superset
      (inter_mem hW (I := Set.Iio b0) (hb0 ▸ hck) (fun b => {e.symm b.1}ᶜ)
        fun b => Ultrafilter.compl_mem_iff_notMem.2 (hp _))
      fun x hx h => Set.mem_iInter.1 hx ⟨e x, h⟩ (by simp)
    exact this.mono fun x hx => hb0 ▸ mk_le_mk_of_subset (Set.Iio_subset_Iio (not_lt.1 hx))
  -- the limit of the ultrafilters V x along W
  refine ⟨W.bind V, fun B hB => ?_, ⟨fun 𝓕 h1 h2 => ?_⟩⟩
  · exact Filter.Eventually.of_forall (f := (W : Filter X)) (p := fun x => B ∈ V x) fun x => hV x hB
  · have h3 : ∀ᶠ x in (W : Filter X), ∀ B ∈ 𝓕, B ∈ V x := Filter.mem_of_superset
      (inter_mem hW (I := 𝓕) h1 (fun B => {x | B.1 ∈ V x}) fun B => h2 _ B.2)
      fun x hx B hB => Set.mem_iInter.1 hx ⟨B, hB⟩
    exact (show ∀ᶠ x in (W : Filter X), ⋂₀ 𝓕 ∈ V x from (h3.and (hlarge _ h1)).mono
      fun x hx => (hV2 x).cardinal_sInter_mem 𝓕 (hx.2.trans_lt (hm x).1) hx.1)

theorem mainT : type_of% @OMA.S_mo_239154.main := fun _ =>
  ⟨fun h => ⟨sc_strongly h, sc_measurable h, unbounded_of_sc h⟩, fun h hu =>
    ⟨menas h hu, fun a ha => (hu a ha).imp fun _ h => ⟨h.1, h.2.1, strongly_measurable h.2.2⟩⟩⟩

end OMA.P_mo_239154

theorem OMA.solution : type_of% @OMA.S_mo_239154.main :=
  OMA.P_mo_239154.mainT
