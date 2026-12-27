import OMAStatements.S_mo_259961
import Mathlib

namespace Aux259961

open OMA.S_mo_259961 Matrix.GeneralLinearGroup

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

lemma det_mem {r : ℕ} {P : Place k Ω} {g : GL (Fin r) Ω} (h : g ∈ integralGL k Ω r P) :
    det g ∈ P.ring.unitGroup := by
  obtain ⟨u, rfl⟩ := h
  rw [Matrix.GeneralLinearGroup.map_det]
  exact P.ring.valuation_unit _

lemma tw_triv {r : ℕ} {P : Place k Ω} {f : Ωˣ} (h : f ∈ P.ring.unitGroup) (g : GL (Fin r) Ω) :
    ((scalar (Fin r) f * g : GL (Fin r) Ω) : GL (Fin r) Ω ⧸ integralGL k Ω r P) = g := by
  rw [scalar_commute]
  exact QuotientGroup.mk_mul_of_mem g ⟨scalar _ (P.ring.unitGroupMulEquiv ⟨f, h⟩), by
    rw [map_scalar]; congr 1⟩

lemma loc_surj (P : Place k Ω) (x : LocalClass k Ω P) : ∃ f, LocalClass.of k Ω P f = x :=
  QuotientGroup.mk'_surjective _ x

lemma loc_one {P : Place k Ω} {f : Ωˣ} : LocalClass.of k Ω P f = 1 ↔ f ∈ P.ring.unitGroup :=
  QuotientGroup.eq_one_iff f

/-- Determinant of a coset. -/
noncomputable def detQ (r : ℕ) (P : Place k Ω) : GL (Fin r) Ω ⧸ integralGL k Ω r P → LocalClass k Ω P :=
  QuotientGroup.kerLift ((LocalClass.of k Ω P).comp det) ∘
    Subgroup.quotientMapOfLE fun _ h => loc_one.2 (det_mem h)

/-- Scaling of cosets by local classes. -/
noncomputable def twQ (r : ℕ) (P : Place k Ω) :
    LocalClass k Ω P →* Equiv.Perm (GL (Fin r) Ω ⧸ integralGL k Ω r P) :=
  QuotientGroup.lift _ ((MulAction.toPermHom _ _).comp (scalar (Fin r))) fun _ h =>
    Equiv.ext fun x => QuotientGroup.induction_on x (tw_triv h)

lemma detQ_mk {r : ℕ} (P : Place k Ω) (g : GL (Fin r) Ω) :
    detQ r P (g : GL (Fin r) Ω ⧸ integralGL k Ω r P) = LocalClass.of k Ω P (det g) := rfl

lemma twQ_mk {r : ℕ} (P : Place k Ω) (f : Ωˣ) (g : GL (Fin r) Ω) :
    twQ r P (LocalClass.of k Ω P f) (g : GL (Fin r) Ω ⧸ integralGL k Ω r P) =
      ((scalar (Fin r) f * g : GL (Fin r) Ω) : GL (Fin r) Ω ⧸ integralGL k Ω r P) := rfl

/-- Determinant of a framed bundle. -/
noncomputable def detF {r : ℕ} (E : FramedBundle k Ω r) : Cartier k Ω :=
  ⟨fun P => detQ r P (E.1 P), fun P₀ =>
    let ⟨U, hU, h1, g, hg⟩ := E.2 P₀
    ⟨U, hU, h1, det g, fun P hP => congrArg (detQ r P) (hg P hP)⟩⟩

/-- Twist of a framed bundle. -/
noncomputable def twF {r : ℕ} (D : Cartier k Ω) (E : FramedBundle k Ω r) : FramedBundle k Ω r :=
  ⟨fun P => twQ r P (D.1 P) (E.1 P), fun P₀ =>
    let ⟨U, hU, h1, g, hg⟩ := E.2 P₀
    let ⟨V, hV, h2, f, hf⟩ := D.2 P₀
    ⟨U ∩ V, hU.inter hV, ⟨h1, h2⟩, scalar (Fin r) f * g, fun P hP =>
      congrArg₂ (twQ r P · ·) (hf P hP.2) (hg P hP.1)⟩⟩

lemma of_surj (L : Pic k Ω) : ∃ D, Pic.of k Ω D = L := QuotientGroup.mk'_surjective _ L

lemma of_one {D : Cartier k Ω} : Pic.of k Ω D = 1 ↔ ∃ f, principal k Ω f = D :=
  QuotientGroup.eq_one_iff D

lemma pic_eq {D D' : Cartier k Ω} : Pic.of k Ω D = Pic.of k Ω D' ↔ ∃ f, D * principal k Ω f = D' := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, of_one]
  exact exists_congr fun _ => eq_inv_mul_iff_mul_eq

/-- Determinant on isomorphism classes. -/
noncomputable def detM {r : ℕ} : Moduli k Ω r → Pic k Ω :=
  Quotient.lift (fun E => Pic.of k Ω (detF E)) fun E E' ⟨γ, h⟩ => by
    apply pic_eq.2
    refine ⟨det γ, Subtype.ext (funext fun P => ?_)⟩
    show detQ r P (E.1 P) * LocalClass.of k Ω P (det γ) = detQ r P (E'.1 P)
    rw [h P]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E.1 P)
    rw [← hg, detQ_mk, ← map_mul, mul_comm, ← map_mul]; rfl

/-- Twist on isomorphism classes. -/
noncomputable def twM {r : ℕ} : Pic k Ω → Moduli k Ω r → Moduli k Ω r :=
  Quotient.map₂ twF fun D _ hD E E' ⟨γ, h⟩ => by
    obtain ⟨f, rfl⟩ := pic_eq.1 (Quotient.sound hD)
    refine ⟨scalar (Fin r) f * γ, fun P => ?_⟩
    show twQ r P (D.1 P * LocalClass.of k Ω P f) (E'.1 P) = _ • twQ r P (D.1 P) (E.1 P)
    rw [h P]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E.1 P)
    obtain ⟨d, hd⟩ := loc_surj P (D.1 P)
    rw [← hg, ← hd, ← map_mul]
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, twQ_mk]
    rw [mul_comm d f, map_mul, mul_assoc, Commute.left_comm (scalar_commute d γ), mul_assoc]

lemma detM_mk {r : ℕ} (E : FramedBundle k Ω r) : detM (Quotient.mk _ E) = Pic.of k Ω (detF E) := rfl

lemma twM_mk {r : ℕ} (D : Cartier k Ω) (E : FramedBundle k Ω r) :
    twM (Pic.of k Ω D) (Quotient.mk _ E) = Quotient.mk _ (twF D E) := rfl

lemma mod_surj {r : ℕ} (E : Moduli k Ω r) : ∃ E', Quotient.mk _ E' = E := Quotient.exists_rep E

lemma isDet_iff {r : ℕ} (E : Moduli k Ω r) (L : Pic k Ω) : IsDet k Ω E L ↔ L = detM E := by
  constructor
  · rintro ⟨E', D, rfl, rfl, h⟩
    rw [detM_mk]
    congr 1
    apply Subtype.ext
    funext P
    obtain ⟨g, h1, h2⟩ := h P
    exact h2.trans (congrArg (detQ r P) h1).symm
  · rintro rfl
    obtain ⟨E', rfl⟩ := mod_surj E
    refine ⟨E', detF E', rfl, rfl, fun P => ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
    exact ⟨g, hg.symm, (congrArg (detQ r P) hg).symm⟩

lemma isTwist_iff {r : ℕ} (E₀ : Moduli k Ω r) (L : Pic k Ω) (E : Moduli k Ω r) :
    IsTwist k Ω E₀ L E ↔ E = twM L E₀ := by
  constructor
  · rintro ⟨E₀', D, E', rfl, rfl, rfl, h⟩
    rw [twM_mk]
    congr 1
    apply Subtype.ext
    funext P
    obtain ⟨g, f, h1, h2, h3⟩ := h P
    exact h3.trans (congrArg₂ (twQ r P · ·) h2 h1).symm
  · rintro rfl
    obtain ⟨E', rfl⟩ := mod_surj E₀
    obtain ⟨D, rfl⟩ := of_surj L
    refine ⟨E', D, twF D E', rfl, rfl, rfl, fun P => ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
    obtain ⟨f, hf⟩ := loc_surj P (D.1 P)
    exact ⟨g, f, hg.symm, hf.symm, (congrArg₂ (twQ r P · ·) hf hg).symm⟩

lemma twM_one {r : ℕ} (E : Moduli k Ω r) : twM 1 E = E := by
  obtain ⟨E', rfl⟩ := mod_surj E
  rw [← map_one (Pic.of k Ω), twM_mk]
  congr 1
  apply Subtype.ext
  funext P
  show twQ r P 1 (E'.1 P) = _
  simp

lemma twM_mul {r : ℕ} (L M : Pic k Ω) (E : Moduli k Ω r) : twM (L * M) E = twM L (twM M E) := by
  obtain ⟨E', rfl⟩ := mod_surj E
  obtain ⟨D, rfl⟩ := of_surj L
  obtain ⟨D', rfl⟩ := of_surj M
  rw [← map_mul, twM_mk, twM_mk, twM_mk]
  congr 1
  apply Subtype.ext
  funext P
  exact DFunLike.congr_fun (map_mul (twQ r P) (D.1 P) (D'.1 P)) (E'.1 P)

lemma detM_tw {r : ℕ} (L : Pic k Ω) (E : Moduli k Ω r) : detM (twM L E) = L ^ r * detM E := by
  obtain ⟨E', rfl⟩ := mod_surj E
  obtain ⟨D, rfl⟩ := of_surj L
  rw [twM_mk, detM_mk, detM_mk, ← map_pow, ← map_mul]
  congr 1
  apply Subtype.ext
  funext P
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E'.1 P)
  obtain ⟨f, hf⟩ := loc_surj P (D.1 P)
  show detQ r P (twQ r P (D.1 P) (E'.1 P)) = D.1 P ^ r * detQ r P (E'.1 P)
  rw [← hg, ← hf, twQ_mk, detQ_mk, detQ_mk]
  simp

lemma tors {P : Place k Ω} {n : ℕ} (hn : n ≠ 0) {x y : LocalClass k Ω P} (h : x ^ n = y ^ n) :
    x = y := by
  rw [← div_eq_one, ← div_pow] at h
  rw [← div_eq_one]
  generalize x / y = z at *
  obtain ⟨f, rfl⟩ := loc_surj P z
  rw [← map_pow, loc_one, ValuationSubring.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow] at h
  rw [loc_one, ValuationSubring.mem_unitGroup_iff]
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 h

lemma root [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) (f : Ωˣ) : ∃ h : Ωˣ, h ^ n = f := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (f : Ω) (Nat.pos_of_ne_zero hn)
  exact ⟨Units.mk0 z (ne_zero_pow hn (hz ▸ f.ne_zero)), Units.ext hz⟩

lemma pic_bij [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) :
    Function.Bijective fun L : Pic k Ω => L ^ n := by
  refine ⟨(injective_iff_map_eq_one (powMonoidHom (α := Pic k Ω) n)).2 fun L hL => ?_,
    fun L => ?_⟩
  · obtain ⟨D, rfl⟩ := of_surj L
    obtain ⟨f, hf⟩ := of_one.1 ((map_pow (Pic.of k Ω) D n).trans hL)
    obtain ⟨h, rfl⟩ := root hn f
    rw [map_pow] at hf
    exact of_one.2 ⟨h, Subtype.ext (funext fun P => tors hn (congrFun (congrArg Subtype.val hf) P))⟩
  · obtain ⟨D, rfl⟩ := of_surj L
    have ex : ∀ P : Place k Ω, ∃ y : LocalClass k Ω P, y ^ n = D.1 P := fun P => by
      obtain ⟨f, hf⟩ := loc_surj P (D.1 P)
      obtain ⟨h, rfl⟩ := root hn f
      exact ⟨LocalClass.of k Ω P h, by rw [← hf, map_pow]⟩
    choose y hy using ex
    refine ⟨Pic.of k Ω ⟨y, fun P₀ => ?_⟩, ?_⟩
    · obtain ⟨U, hU, h1, f, hf⟩ := D.2 P₀
      obtain ⟨h, rfl⟩ := root hn f
      exact ⟨U, hU, h1, h, fun P hP => tors hn (by rw [hy P, hf P hP]; exact map_pow _ _ _)⟩
    · show Pic.of k Ω _ ^ n = _
      rw [← map_pow]
      congr 1
      exact Subtype.ext (funext hy)

end Aux259961

open Aux259961 in
theorem OMA.solution : type_of% @OMA.S_mo_259961.main := by
  intro k Ω _ _ _ _ r hr
  have hb := pic_bij (k := k) (Ω := Ω) hr.ne'
  refine ⟨fun n hn => pic_bij hn, fun E => ⟨_, (isDet_iff E _).2 rfl, fun L =>
    (isDet_iff E L).1⟩, fun E₀ L => ⟨_, (isTwist_iff _ _ _).2 rfl, fun E =>
    (isTwist_iff _ _ _).1⟩, fun E₀ E L M h1 h2 => ?_, fun E => ?_⟩
  · rw [isDet_iff] at h1 ⊢
    rw [isTwist_iff] at h2
    rw [h2, detM_tw, h1]
  · obtain ⟨L, hL : L ^ r = detM E⟩ := hb.2 (detM E)
    refine ⟨(twM L⁻¹ E, L), ⟨(isDet_iff _ _).2 ?_, (isTwist_iff _ _ _).2 ?_⟩, ?_⟩
    · rw [detM_tw, ← hL, inv_pow, inv_mul_cancel]
    · show E = twM L (twM L⁻¹ E)
      rw [← twM_mul, mul_inv_cancel, twM_one]
    · rintro ⟨E₀, M⟩ ⟨h1, h2⟩
      rw [isDet_iff] at h1
      rw [isTwist_iff] at h2
      simp only at h1 h2
      obtain rfl : M = L := hb.1 (show M ^ r = L ^ r by rw [hL, h2, detM_tw, ← h1, mul_one])
      rw [h2, ← twM_mul, inv_mul_cancel, twM_one]
