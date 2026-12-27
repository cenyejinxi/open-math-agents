import OMAStatements.S_mo_50503
import Mathlib

section

open OMA.S_mo_50503 TensorAlgebra Finset

namespace P50503

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {ε : V →ₗ[R] V}

lemma sgn_iota (v : V) : sgn ε (ι R v) = ι R (ε v) := by
  simp [sgn]

lemma sgn_sgn (hε : ε.comp ε = LinearMap.id) (a : TensorAlgebra R V) : sgn ε (sgn ε a) = a := by
  have : ∀ v, ε (ε v) = v := LinearMap.congr_fun hε
  induction a using TensorAlgebra.induction <;> simp [sgn_iota, *]

lemma odd_one {D : Module.End R (TensorAlgebra R V)}
    (h : ∀ a b, D (a * b) = D a * b + sgn ε a * D b) : D 1 = 0 := by
  simpa using h 1 1

lemma odd_add {k : ℕ} {D E : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D)
    (h' : IsOddDer ε k E) : IsOddDer ε k (D + E) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun v => ?_⟩
  · simp only [LinearMap.add_apply, h.1, h'.1]; noncomm_ring
  · simp only [LinearMap.add_apply, map_add, h.2.1, h'.2.1]; abel
  · exact Submodule.add_mem _ (h.2.2 v) (h'.2.2 v)

lemma odd_sub {k : ℕ} {D E : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε k D)
    (h' : IsOddDer ε k E) : IsOddDer ε k (D - E) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun v => ?_⟩
  · simp only [LinearMap.sub_apply, h.1, h'.1]; noncomm_ring
  · simp only [LinearMap.sub_apply, map_sub, h.2.1, h'.2.1]; abel
  · exact Submodule.sub_mem _ (h.2.2 v) (h'.2.2 v)

/-- The upper triangular matrix that encodes an odd derivation. -/
noncomputable def matL (ε : V →ₗ[R] V) (f : V →ₗ[R] TensorAlgebra R V) :
    V →ₗ[R] Matrix (Fin 2) (Fin 2) (TensorAlgebra R V) where
  toFun v := !![ι R (ε v), f v; 0, ι R v]
  map_add' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

noncomputable def matH (ε : V →ₗ[R] V) (f : V →ₗ[R] TensorAlgebra R V) :
    TensorAlgebra R V →ₐ[R] Matrix (Fin 2) (Fin 2) (TensorAlgebra R V) := TensorAlgebra.lift R (matL ε f)

lemma matH_iota (f : V →ₗ[R] TensorAlgebra R V) (v : V) :
    matH ε f (ι R v) = !![ι R (ε v), f v; 0, ι R v] := by
  simp [matH, matL]

lemma matH_shape (f : V →ₗ[R] TensorAlgebra R V) (a : TensorAlgebra R V) :
    matH ε f a 0 0 = sgn ε a ∧ matH ε f a 1 0 = 0 ∧ matH ε f a 1 1 = a := by
  induction a using TensorAlgebra.induction <;>
    simp_all [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply, matH_iota, sgn_iota]

noncomputable def oddD (ε : V →ₗ[R] V) (f : V →ₗ[R] TensorAlgebra R V) : Module.End R (TensorAlgebra R V) :=
  (Matrix.entryLinearMap R (TensorAlgebra R V) (0 : Fin 2) (1 : Fin 2)).comp (matH ε f).toLinearMap

lemma oddD_apply (f : V →ₗ[R] TensorAlgebra R V) (a) : oddD ε f a = matH ε f a 0 1 := rfl

lemma oddD_iota (f : V →ₗ[R] TensorAlgebra R V) (v : V) : oddD ε f (ι R v) = f v := by
  rw [oddD_apply, matH_iota]; simp

lemma oddD_mul (f : V →ₗ[R] TensorAlgebra R V) (a b) :
    oddD ε f (a * b) = oddD ε f a * b + sgn ε a * oddD ε f b := by
  simp only [oddD_apply, map_mul, Matrix.mul_apply, Fin.sum_univ_two, (matH_shape f a).1,
    (matH_shape f b).2.2]
  rw [add_comm]

lemma oddD_isOdd (k : ℕ) (f : V →ₗ[R] TensorAlgebra R V) (h1 : ∀ v, f v ∈ len R V k)
    (h2 : ∀ v, sgn ε (f v) = - f (ε v)) : IsOddDer ε k (oddD ε f) := by
  refine ⟨oddD_mul f, fun a => ?_, fun v => by rw [oddD_iota]; exact h1 v⟩
  induction a using TensorAlgebra.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, odd_one (oddD_mul (ε := ε) f)]
  | ι v => rw [sgn_iota, oddD_iota, oddD_iota, h2]
  | mul a b ha hb =>
    rw [oddD_mul, map_add, map_mul, map_mul, ha, hb, map_mul, oddD_mul]; noncomm_ring
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel

lemma odd_len {i : ℕ} {D : Module.End R (TensorAlgebra R V)} (h : IsOddDer ε i D) (m : ℕ) :
    ∀ x ∈ len R V (m + 1), D x ∈ len R V (m + i) := by
  induction m with
  | zero =>
    intro x hx
    rw [len, zero_add, pow_one] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [zero_add]
    exact h.2.2 v
  | succ m ih =>
    intro x hx
    rw [len, pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rintro _ ⟨v, rfl⟩ b hb
    rw [h.1, sgn_iota]
    exact add_mem (by rw [len, add_comm (m + 1), pow_add]; exact Submodule.mul_mem_mul (h.2.2 v) hb)
      (by rw [len, Nat.add_right_comm, pow_succ']; exact Submodule.mul_mem_mul ⟨_, rfl⟩ (ih b hb))

/-- Splitting off the outer terms of the sum over i + j = n + 1. -/
lemma sum_split (D : ℕ → Module.End R (TensorAlgebra R V)) (h0 : D 0 = 0) (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ antidiagonal (n + 1), D p.1 * D p.2 = D 1 * D n + D n * D 1 + obstruction D n := by
  rw [← sum_filter_add_sum_filter_not (antidiagonal (n + 1)) (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2)]
  have : (antidiagonal (n + 1)).filter (fun p => ¬ (2 ≤ p.1 ∧ 2 ≤ p.2)) =
      {(0, n + 1), (1, n), (n, 1), (n + 1, 0)} := by
    ext ⟨i, j⟩
    simp
    omega
  rw [this, sum_insert (by simp <;> omega), sum_insert (by simp <;> omega), sum_insert (by simp), sum_singleton]
  simp only [h0, zero_mul, mul_zero, zero_add, add_zero, obstruction]
  abel

lemma obs_congr {D E : ℕ → Module.End R (TensorAlgebra R V)} (n : ℕ)
    (h : ∀ k, 2 ≤ k → k ≤ n - 1 → D k = E k) : obstruction D n = obstruction E n := by
  refine sum_congr rfl fun p hp => ?_
  simp at hp
  rw [h p.1 (by omega) (by omega), h p.2 (by omega) (by omega)]

lemma sc {D F : ℕ → Module.End R (TensorAlgebra R V)} {N : ℕ} (h0 : D 0 = 0) (h0' : F 0 = 0)
    (h : ∀ k, 1 ≤ k → k ≤ N → D k = F k) :
    ∑ p ∈ antidiagonal (N + 1), D p.1 * D p.2 = ∑ p ∈ antidiagonal (N + 1), F p.1 * F p.2 :=
  sum_congr rfl fun p hp => by
    simp at hp
    by_cases a : p.1 = 0
    · simp [a, h0, h0']
    by_cases b : p.2 = 0
    · simp [b, h0, h0']
    rw [h p.1 (by omega) (by omega), h p.2 (by omega) (by omega)]

lemma upd {m : ℕ} {D : ℕ → Module.End R (TensorAlgebra R V)} (hm : 3 ≤ m) (h : IsCoA ε (m - 1) D)
    (E : Module.End R (TensorAlgebra R V)) :
    IsCoA ε m (Function.update D m E) ↔ IsOddDer ε m E ∧ obstruction D m = - (D 1 * E + E * D 1) := by
  have u : ∀ k, k ≠ m → Function.update D m E k = D k := fun k hk => Function.update_of_ne hk _ _
  have u0 : Function.update D m E 0 = 0 := (u 0 (by omega)).trans h.1
  have hs := sum_split _ u0 m (by omega)
  rw [u 1 (by omega), Function.update_self, obs_congr (E := D) m fun k _ hk => u k (by omega)] at hs
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨by simpa using h1 m (by omega) le_rfl,
      eq_neg_of_add_eq_zero_right (hs.symm.trans (h2 m (by omega) le_rfl))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨u0, fun k hk hk' => ?_, fun N hN hN' => ?_⟩
    · by_cases e : k = m
      · subst e; simpa using h1
      · rw [u k e]; exact h.2.1 k hk (by omega)
    · by_cases e : N = m
      · subst e
        rw [hs, h2, add_neg_cancel]
      · exact (sc u0 h.1 fun k _ hk => u k (by omega)).trans (h.2.2 N hN (by omega))

end P50503

open P50503 in
theorem OMA.solution : type_of% @OMA.S_mo_50503.main := by
  intro R V _ _ _ ε hε
  refine ⟨fun k f h1 h2 => ⟨oddD ε f, ⟨oddD_isOdd k f h1 h2, oddD_iota f⟩, fun E hE => ?_⟩, ?_⟩
  · refine LinearMap.ext fun a => ?_
    induction a using TensorAlgebra.induction with
    | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, odd_one hE.1.1, odd_one (oddD_mul (ε := ε) f)]
    | ι v => rw [hE.2, oddD_iota]
    | mul a b ha hb => rw [hE.1.1, oddD_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  intro n D hn h
  refine ⟨?_, ?_, exists_congr fun E => upd hn h E, fun E E' hE => ?_, fun hn' C hC hz => ?_,
    fun hn' h1 C => ?_⟩
  · unfold obstruction
    generalize hs : (antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2) = s
    have hD : ∀ p ∈ s, IsOddDer ε p.1 (D p.1) ∧ IsOddDer ε p.2 (D p.2) := by
      intro p hp
      simp [← hs] at hp
      exact ⟨h.2.1 _ (by omega) (by omega), h.2.1 _ (by omega) (by omega)⟩
    refine ⟨fun a b => ?_, fun a => ?_, fun v => ?_⟩
    · have hswap : ∑ p ∈ s, sgn ε (D p.2 a) * D p.1 b = ∑ p ∈ s, sgn ε (D p.1 a) * D p.2 b :=
        sum_equiv (.prodComm _ _) (fun p => by simp [← hs]; omega) fun _ _ => rfl
      simp only [LinearMap.sum_apply, Module.End.mul_apply]
      rw [sum_mul, mul_sum]
      have : ∀ p ∈ s, D p.1 (D p.2 (a * b)) = D p.1 (D p.2 a) * b + a * D p.1 (D p.2 b) +
            (sgn ε (D p.2 a) * D p.1 b - sgn ε (D p.1 a) * D p.2 b) := by
        intro p hp
        obtain ⟨h1, h2⟩ := hD p hp
        have h3 : D p.1 (sgn ε a) = - sgn ε (D p.1 a) := by rw [h1.2.1, neg_neg]
        rw [h2.1, map_add, h1.1, h1.1, sgn_sgn hε, h3]
        noncomm_ring
      rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_sub_distrib, hswap, sub_self,
        add_zero]
    · simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨h1, h2⟩ := hD p hp
      rw [h1.2.1, h2.2.1, map_neg, neg_neg]
    · simp only [LinearMap.sum_apply, Module.End.mul_apply]
      refine Submodule.sum_mem _ fun p hp => ?_
      obtain ⟨h1, h2⟩ := hD p hp
      simp [← hs] at hp
      rw [show n = p.2 - 1 + p.1 by omega]
      exact odd_len h1 _ _ (by rw [Nat.sub_add_cancel (by omega)]; exact h2.2.2 v)
  · let d := Function.update D n 0
    have hd : ∀ i, i ≠ n → d i = D i := fun i hi => Function.update_of_ne hi _ _
    have d0 : d 0 = 0 := (hd 0 (by omega)).trans h.1
    let S : ℕ → Module.End R (TensorAlgebra R V) := fun m => ∑ p ∈ antidiagonal m, d p.1 * d p.2
    have hS : ∀ m, m ≤ n → S m = 0 := by
      rintro (_ | _ | N) hm
      iterate 2 simp [S, d0, Finset.Nat.antidiagonal_succ]
      exact (sc d0 h.1 fun k _ hk => hd k (by omega)).trans (h.2.2 (N + 1) (by omega) (by omega))
    have hSn : S (n + 1) = obstruction D n := (sum_split d d0 n (by omega)).trans (by
      rw [show d n = 0 from Function.update_self .., obs_congr n fun k _ hk => hd k (by omega)]; simp)
    let P : PowerSeries (Module.End R (TensorAlgebra R V)) := PowerSeries.mk d
    have hP : ∀ m, PowerSeries.coeff m (P * P) = S m := fun m => by
      simp [PowerSeries.coeff_mul, P, S]
    have e := congrArg (PowerSeries.coeff (n + 1 + 1)) (mul_assoc P P P)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at e
    simp only [hP] at e
    simp only [P, PowerSeries.coeff_mk] at e
    nth_rw 2 [← Finset.Nat.sum_antidiagonal_swap] at e
    rw [sum_eq_single_of_mem (n + 1, 1) (by simp), sum_eq_single_of_mem (n + 1, 1) (by simp)] at e
    · simpa [hSn, hd 1 (by omega)] using e.symm
    all_goals rintro ⟨i, _ | j⟩ hp hne <;> simp at hp hne <;>
      first | simp [hS i (by omega)] | simp [d0]
  · rw [upd hn h] at hE ⊢
    rw [hE.2, neg_inj, eq_comm, mul_sub, sub_mul, sub_add_sub_comm, sub_eq_zero]
    exact and_congr_left' ⟨fun a => odd_sub a hE.1, fun a => by simpa using odd_add a hE.1⟩
  · have hm : IsCoA ε (n - 1 - 1) D :=
      ⟨h.1, fun k a b => h.2.1 k a (by omega), fun N a b => h.2.2 N a (by omega)⟩
    refine ⟨(upd (by omega) hm _).2 ⟨odd_add (h.2.1 _ (by omega) le_rfl) hC, ?_⟩, ?_⟩
    · rw [((upd (by omega) hm (D (n - 1))).1 (by rwa [Function.update_eq_self])).2, mul_add,
        add_mul, add_add_add_comm, hz, add_zero]
    rw [← sub_eq_iff_eq_add', obstruction, obstruction, ← sum_sub_distrib,
      sum_eq_add_of_mem (2, n - 1) (n - 1, 2) (by simp; omega) (by simp; omega) (by simp; omega)]
    · simp [Function.update_of_ne (show 2 ≠ n - 1 by omega)]
      noncomm_ring
    rintro ⟨i, j⟩ hp hne
    simp at hp hne
    simp [Function.update_of_ne (show i ≠ n - 1 by omega),
      Function.update_of_ne (show j ≠ n - 1 by omega)]
  · rw [show D 2 * (D 2 * C + C * D 2) - (D 2 * C + C * D 2) * D 2 =
        D 2 * D 2 * C - C * (D 2 * D 2) by noncomm_ring,
      show D 2 * D 2 = 0 by
        simpa [Finset.Nat.sum_antidiagonal_succ, h.1, h1] using h.2.2 3 (by omega) (by omega)]
    simp

end
