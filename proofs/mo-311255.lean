import OMAStatements.S_mo_311255
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_311255

lemma d_X (p : ℕ × ℕ) : d (X p) = dh p := by simp [d]

lemma d_h (i j : ℕ) : d (h i j) = dh (i, j) := d_X _

lemma two_R (a : R) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma dd_dh (p : ℕ × ℕ) : d (dh p) = 0 := by
  obtain ⟨n, j⟩ := p
  simp only [dh, map_sum, Derivation.leibniz, d_h, smul_eq_mul, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sigma']
  convert two_R _ using 2
  refine Finset.sum_nbij' (fun x => ⟨x.1 + 1 + x.2, x.1⟩) (fun x => ⟨x.2, x.1 - 1 - x.2⟩)
    ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨a, b⟩ hx <;>
    simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.injEq, heq_eq_eq, true_and,
      and_true] at hx ⊢ <;> try omega
  rw [show n - 1 - (a + 1 + b) = n - 1 - a - 1 - b by omega,
    show j + (a + 1 + b) + 1 = j + a + 1 + b + 1 by omega,
    show a + 1 + b - 1 - a = b by omega]
  ring

lemma dd (f : R) : d (d f) = 0 := by
  induction f using MvPolynomial.induction_on <;> simp_all [d_X, dd_dh, mul_comm, two_R]

/-- evaluation at the indicator of a set -/
noncomputable def ev (P : ℕ × ℕ → Prop) [DecidablePred P] : R →ₐ[ZMod 2] ZMod 2 :=
  aeval (fun q => if P q then 1 else 0)

lemma nb (P : ℕ × ℕ → Prop) [DecidablePred P]
    (H : ∀ a b j, P (a, j + b + 1) → P (b, j) → False) (f : R) : ev P (d f) = 0 := by
  have e (q : ℕ × ℕ) : ev P (dh q) = 0 := by
    simp only [dh, map_sum, map_mul, ev, h, aeval_X]
    exact Finset.sum_eq_zero fun k _ => by
      have := H (q.1 - 1 - k) k q.2
      split_ifs <;> simp_all
  induction f using MvPolynomial.induction_on <;> simp_all [d_X]

lemma ev_lin (i j : ℕ) (q : ℕ × ℕ) :
    ev (fun q => q = (i, j + 1) ∨ q = (0, j)) (dh q) = if q = (i + 1, j) then 1 else 0 := by
  rw [dh, map_sum]
  split_ifs with hq
  · subst hq
    rw [Finset.sum_eq_single 0] <;> simp +contextual [ev, h]
  · refine Finset.sum_eq_zero fun k hk => ?_
    simp [ev, h, Prod.ext_iff] at hq hk ⊢
    omega

lemma lin_repr (f : R) (hf : f.IsHomogeneous 1) :
    ∃ c : (ℕ × ℕ) →₀ ZMod 2, (c.sum fun i a => a • (X i : R)) = f :=
  Finsupp.mem_span_range_iff_exists_finsupp.1
    (by rw [← homogeneousSubmodule_one_eq_span_X]; exact hf)

lemma lin_cycle (f : R) (hf : f.IsHomogeneous 1) (h0 : d f = 0) :
    f ∈ Submodule.span (ZMod 2) (Set.range fun j => h 0 j) := by
  obtain ⟨c, rfl⟩ := lin_repr f hf
  have key (i j : ℕ) : c (i + 1, j) = 0 := by
    simpa [Finsupp.sum, d_X, ev_lin] using
      congrArg (ev fun q => q = (i, j + 1) ∨ q = (0, j)) h0
  refine Submodule.sum_mem _ fun p _ => ?_
  obtain ⟨_ | a, b⟩ := p
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · simp [key]

lemma low (f : R) (n : ℕ) (hn : n ≤ 1) (hf : (d f).IsHomogeneous n) : d f = 0 := by
  have := fun p => nb (· = p) (by simp only [Prod.ext_iff]; omega) f
  generalize d f = g at *
  interval_cases n
  · obtain ⟨c, rfl⟩ : ∃ c, g = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by simpa using hf.totalDegree_le)⟩
    simpa [ev] using this 0
  · obtain ⟨c, rfl⟩ := lin_repr g hf
    simp [ev, Finsupp.sum] at this
    simp [Finsupp.sum, this]

lemma dZ (f : S) (hf : f ∈ Z) : dS f = 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rcases hx with rfl | rfl | rfl <;> simp [dS, pow_two, CharTwo.add_self_eq_zero]
  | _ => simp_all

lemma decomp (f : S) : ∃ a ∈ Z, ∃ b ∈ Z, f = a + X 2 * b := by
  have x0 : (X 0 : S) ∈ Z := Algebra.subset_adjoin (by simp)
  have x1 : (X 1 : S) ∈ Z := Algebra.subset_adjoin (by simp)
  have x2 : (X 2 ^ 2 : S) ∈ Z := Algebra.subset_adjoin (by simp)
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a, Z.algebraMap_mem a, 0, Z.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    obtain ⟨c, hc, e, he, rfl⟩ := hq
    exact ⟨_, Z.add_mem ha hc, _, Z.add_mem hb he, by ring⟩
  | mul_X p n hp =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    fin_cases n
    · exact ⟨_, Z.mul_mem ha x0, _, Z.mul_mem hb x0, by simp; ring⟩
    · exact ⟨_, Z.mul_mem ha x1, _, Z.mul_mem hb x1, by simp; ring⟩
    · exact ⟨_, Z.mul_mem hb x2, _, ha, by simp; ring⟩

lemma dXb (a b : S) (ha : a ∈ Z) (hb : b ∈ Z) : dS (a + X 2 * b) = X 0 * X 1 * b := by
  rw [map_add, Derivation.leibniz, dZ a ha, dZ b hb]
  simp [dS, mul_comm]

lemma inc_d (f : S) : inc (dS f) = d (inc f) := by
  induction f using MvPolynomial.induction_on with
  | mul_X p n hp =>
    have : inc (dS (X n)) = d (inc (X n)) := by
      fin_cases n <;> simp [dS, inc, d_X, dh, h, mul_comm]
    simp [hp, this]
  | _ => simp_all [inc]

end OMA_Helpers

open MvPolynomial OMA.S_mo_311255 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_311255.main := by
  refine ⟨dd, ⟨low, fun f hf => ⟨lin_cycle f hf, fun hm => ?_⟩⟩,
    ⟨fun i j => ⟨by simp [pow_two, two_R], ?_⟩, fun i j => ⟨by simp [d_h, dh], ?_, ?_⟩,
      fun i => ⟨?_, ?_⟩⟩, rename_injective _ (by decide), inc_d, fun f => ⟨?_, dZ f⟩,
    fun f => ⟨?_, ?_⟩⟩
  · clear hf
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; simp [d_h, dh]
    | _ => simp_all
  · rintro ⟨g, hg⟩
    simpa [hg, ev, h] using nb (· = (i, j)) (by simp only [Prod.mk.injEq]; omega) g
  · rintro ⟨g, hg⟩
    by_contra
    simpa [hg, ev, h] using
      nb (fun q => q = (0, i) ∨ q = (0, j)) (by simp only [Prod.mk.injEq]; omega) g
  · rintro (rfl | rfl)
    · exact ⟨h 1 i, by simp [d_h, dh, mul_comm]⟩
    · exact ⟨h 1 j, by simp [d_h, dh]⟩
  · simp [d_h, dh, Finset.sum_range_succ]
    ring_nf
    simp [CharTwo.two_eq_zero]
  · rintro ⟨g, hg⟩
    simpa [hg, ev, h] using
      nb (fun q => q = (1, i) ∨ q = (1, i + 1)) (by simp only [Prod.mk.injEq]; omega) g
  · intro hf
    obtain ⟨a, ha, b, hb, rfl⟩ := decomp f
    rw [dXb a b ha hb] at hf
    simp_all [X_ne_zero]
  · rintro ⟨g, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := decomp g
    exact ⟨b, hb, dXb a b ha hb⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, dXb 0 c Z.zero_mem hc⟩
