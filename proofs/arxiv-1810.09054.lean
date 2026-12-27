import OMAStatements.S_arxiv_1810_09054

namespace OMA.P_arxiv_1810_09054

open OMA.S_arxiv_1810_09054

variable {q : ℂ} {l : ℕ}

/-! ### Reduction to generic q (only the trinomial identity needs it) -/

lemma cont_gb (k n : ℕ) : Continuous fun z : ℂ => gb (Complex.exp z) k n := by
  induction k generalizing n with
  | zero => cases n <;> simp [gb, continuous_const]
  | succ k ih =>
    cases n <;> simp only [gb, continuous_const]
    have h : ∀ m : ℤ, Continuous fun z : ℂ => Complex.exp z ^ m := fun m =>
      Complex.continuous_exp.zpow₀ m fun a => .inl (Complex.exp_ne_zero a)
    exact ((h _).mul (ih _)).add ((h _).mul (ih _))

/-- Generic parameters. -/
def Gen (q : ℂ) : Prop := q ≠ 0 ∧ orderOf (q ^ 2) = 0

lemma dense_gen : Dense {z : ℂ | Gen (Complex.exp z)} := by
  refine ((Set.countable_iUnion fun n : ℕ => Set.countable_range fun m : ℤ => m * (2 * Real.pi * Complex.I) / n).dense_compl
    ℂ).mono fun z hz => ?_
  refine ⟨Complex.exp_ne_zero z, orderOf_eq_zero_iff'.2 fun n hn h1 => hz ?_⟩
  rw [← pow_mul, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  exact Set.mem_iUnion.2 ⟨2 * n, m, by simp [← hm, hn.ne']⟩

lemma generic {f g : ℂ → ℂ} (hf : Continuous fun z => f (Complex.exp z)) (hg : Continuous fun z => g (Complex.exp z))
    (h : ∀ q, Gen q → f q = g q) (q : ℂ) (hq : q ≠ 0) : f q = g q := by
  simpa [Complex.exp_log hq] using congrFun (hf.ext_on dense_gen hg fun z => h _) q.log

/-- Unnormalized quantum integer. -/
noncomputable def br (q : ℂ) (n : ℤ) : ℂ := q ^ n - q ^ (-n)

lemma ord_iff {x : ℂ} (hx : x ≠ 0) (n : ℤ) : (orderOf x : ℤ) ∣ n ↔ x ^ n = 1 := by
  have h1 : orderOf x = orderOf (Units.mk0 x hx) := by rw [← orderOf_units]; rfl
  rw [h1, orderOf_dvd_iff_zpow_eq_one, Units.ext_iff]
  simp

lemma br_zero_iff (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (n : ℤ) : br q n = 0 ↔ (l : ℤ) ∣ n := by
  rw [← ho, ord_iff (pow_ne_zero 2 hq), sq, mul_zpow, br, zpow_neg, sub_eq_zero, mul_eq_one_iff_eq_inv₀ (zpow_ne_zero n hq)]

noncomputable def fac (q : ℂ) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, br q (j + 1)

lemma fac_succ (n : ℕ) : fac q (n + 1) = fac q n * br q (n + 1) := Finset.prod_range_succ _ _

lemma fac_ne (h : Gen q) (n : ℕ) : fac q n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => by simp [br_zero_iff h.1 h.2]; omega

lemma gb_zero' (q : ℂ) (k : ℕ) : gb q k 0 = 1 := by cases k <;> rfl

lemma gb_lt (q : ℂ) : ∀ {k n : ℕ}, k < n → gb q k n = 0
  | 0, _ + 1, _ => rfl
  | k + 1, n + 1, h => by simp [gb, gb_lt q (by omega : k < n + 1), gb_lt q (by omega : k < n)]
  | _, 0, h => by omega

lemma gb_self (q : ℂ) : ∀ k, gb q k k = 1
  | 0 => rfl
  | k + 1 => by simp [gb, gb_lt q k.lt_succ_self, gb_self q k]

/-- The factorial formula (an identity of Laurent polynomials). -/
lemma gb_fac (hq : q ≠ 0) (n m : ℕ) : gb q (n + m) n * (fac q n * fac q m) = fac q (n + m) := by
  induction n generalizing m with
  | zero => simp [fac, gb_zero']
  | succ n ih =>
    induction m with
    | zero => simp [fac, gb_self]
    | succ m ihm =>
      have h2 := ih (m + 1)
      rw [← add_assoc, Nat.add_right_comm, fac_succ m] at h2
      rw [← add_assoc, fac_succ (n + 1 + m), fac_succ m, fac_succ n]
      rw [fac_succ n] at ihm
      linear_combination (norm := (simp [gb, br, zpow_add₀ hq, zpow_sub₀ hq]; field_simp; ring))
        q ^ (n + 1) * br q (m + 1) * ihm + q ^ (-(m : ℤ) - 1) * br q (n + 1) * h2

/-- The trinomial identity. -/
lemma trin (a n m : ℕ) : ∀ q : ℂ, q ≠ 0 →
    gb q (a + n + m) m * gb q (a + n) n = gb q (n + m) n * gb q (a + n + m) (n + m) :=
  generic ((cont_gb _ _).mul (cont_gb _ _)) ((cont_gb _ _).mul (cont_gb _ _)) fun q h => by
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (fac_ne h m) (fac_ne h n)) (fac_ne h a)) ?_
    linear_combination (norm := ring_nf) gb q (a + n + m) m * fac q m * gb_fac h.1 n a + gb_fac h.1 m (a + n)
      - gb q (a + n + m) (n + m) * fac q a * gb_fac h.1 n m - gb_fac h.1 (n + m) a

/-- The absorption identity, by induction with the Pascal rule. -/
lemma absorb (hq : q ≠ 0) (k n : ℕ) :
    br q ((n + 1 : ℕ) : ℤ) * gb q (k + 1) (n + 1) = br q ((k + 1 : ℕ) : ℤ) * gb q k n := by
  induction k generalizing n with
  | zero => cases n <;> simp [gb]
  | succ k ih =>
    rcases n with _ | n
    · linear_combination (norm := (simp [gb, br, zpow_add₀ hq]; field_simp; ring)) q * ih 0
    · linear_combination (norm := (simp [gb, br, zpow_add₀ hq, zpow_sub₀ hq]; field_simp; ring))
        q ^ (n + 2) * ih (n + 1) + q ^ ((n : ℤ) - k + 1) * ih n

/-! ### Operators -/

lemma op_v (f : ℕ → M) (k : ℕ) : op f (v k) = f k := by
  simp [op, v]

lemma op_ext {A C : M →ₗ[ℂ] M} (h : ∀ k, A (v k) = C (v k)) : A = C :=
  Finsupp.lhom_ext' fun k => LinearMap.ext_ring (h k)

lemma qn_eq (q : ℂ) (n : ℤ) : qn q n = br q n / (q - q⁻¹) := rfl

lemma den_ne (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) : q - q⁻¹ ≠ 0 := fun h => by
  have := Int.le_of_dvd one_pos ((br_zero_iff hq ho 1).1 (by simpa [br] using h))
  omega

lemma qn_zero_iff (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (n : ℤ) : qn q n = 0 ↔ (l : ℤ) ∣ n := by
  rw [qn_eq, div_eq_zero_iff, br_zero_iff hq ho, or_iff_left (den_ne hq ho hl)]

/-- A product over a string which meets a multiple of l is zero. -/
lemma prod_zero (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (a : ℤ) (n : ℕ) (m : ℤ) (h1 : (l : ℤ) ∣ m) (h2 : a < m)
    (h3 : m ≤ a + n) : ∏ j ∈ Finset.range n, qn q (a + n - j) = 0 := by
  refine Finset.prod_eq_zero (i := (a + n - m).toNat) (Finset.mem_range.2 (by omega)) ?_
  rw [qn_zero_iff hq ho hl]
  convert h1 using 1
  omega

lemma E_v (lam : ℤ) (n k : ℕ) : E q lam n (v k) = if n ≤ k then (gb q k n * ∏ j ∈ Finset.range n, qn q (lam - k + n - j)) • v (k - n)
    else 0 := op_v _ _

lemma F_v (k : ℕ) : F (v k) = v (k + 1) := op_v _ _

lemma K_v (lam : ℤ) (k : ℕ) : K q lam (v k) = q ^ (lam - 2 * (k : ℤ)) • v k := op_v _ _

lemma E_v_zero {lam : ℤ} {n k : ℕ} (h : n ≤ k) :
    E q lam n (v k) = 0 ↔ gb q k n = 0 ∨ ∏ j ∈ Finset.range n, qn q (lam - k + n - j) = 0 := by
  rw [E_v, if_pos h, smul_eq_zero, mul_eq_zero]
  exact or_iff_left (by simp [v])

lemma singular (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (lam : ℤ) (k : ℕ) :
    (∀ n, 1 ≤ n → E q lam n (v k) = 0) ↔ (l : ℤ) ∣ k ∨ (l : ℤ) ∣ lam + 1 - k := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · left; simp
    rcases (E_v_zero hk).1 (h 1 le_rfl) with h1 | h1
    · left
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h2 := absorb hq m 0
      rw [h1, gb_zero', mul_zero, mul_one] at h2
      exact (br_zero_iff hq ho _).1 h2.symm
    · right
      rw [Finset.prod_range_one, qn_zero_iff hq ho hl] at h1
      convert h1 using 1
      push_cast
      ring
  · intro h n hn
    rcases lt_or_ge k n with hk | hk
    · rw [E_v, if_neg (by omega)]
    rw [E_v_zero hk]
    rcases h with h | h
    · rcases lt_or_ge n l with hnl | hnl
      · left
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have h2 := absorb hq m n'
        rw [(br_zero_iff hq ho _).2 h, zero_mul] at h2
        refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
        have h5 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 ((br_zero_iff hq ho _).1 h3))
        omega
      · right
        have hl0 : (0 : ℤ) < l := by omega
        have e1 := Int.emod_nonneg (lam - k + n) hl0.ne'
        have e2 := Int.emod_lt_of_pos (lam - k + n) hl0
        exact prod_zero hq ho hl (lam - k) n (lam - k + n - (lam - k + n) % l) Int.dvd_self_sub_emod (by omega) (by omega)
    · right
      exact prod_zero hq ho hl (lam - k) n _ h (by omega) (by omega)

lemma rel_EE (hq : q ≠ 0) (lam : ℤ) (n m : ℕ) : E q lam n ∘ₗ E q lam m = gb q (n + m) n • E q lam (n + m) := by
  refine op_ext fun k => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, E_v, E_v]
  by_cases h : n + m ≤ k
  · obtain ⟨a, rfl⟩ : ∃ a, k = a + n + m := ⟨k - (n + m), by omega⟩
    rw [if_pos (by omega), if_pos h, map_smul, show a + n + m - m = a + n by omega, E_v, if_pos (by omega), smul_smul, smul_smul,
      show a + n + m - (n + m) = a by omega, show a + n - n = a by omega, Finset.prod_range_add]
    congr 1
    push_cast
    linear_combination (norm := ring_nf) (∏ j ∈ Finset.range n, qn q (lam - a - j))
      * (∏ j ∈ Finset.range m, qn q (lam - a - n - j)) * trin a n m q hq
  · rw [if_neg h, smul_zero]
    split_ifs with h1
    · rw [map_smul, E_v, if_neg (by omega), smul_zero]
    · rw [map_zero]

/-- The scalar form of the relation between E^(n + 1) and F. -/
lemma scal (hq : q ≠ 0) (k n : ℕ) (a : ℤ) :
    gb q (k + 1) (n + 1) * qn q a - gb q k (n + 1) * qn q (a + n + 1) = qn q (a - k + n) * gb q k n := by
  have h3 : gb q (k + 1) (n + 1) * br q a - gb q k (n + 1) * br q (a + n + 1) = br q (a - k + n) * gb q k n := by
    linear_combination (norm := (simp [gb, br, zpow_add₀ hq, zpow_sub₀ hq]; field_simp; ring))
      -q ^ (-a - n - 1) * absorb hq k n
  simp only [qn_eq]
  linear_combination h3 / (q - q⁻¹)

lemma rel_EF (hq : q ≠ 0) (lam : ℤ) (n : ℕ) :
    E q lam (n + 1) ∘ₗ F - F ∘ₗ E q lam (n + 1) = E q lam n ∘ₗ B q lam n := by
  refine op_ext fun k => ?_
  have e3 := scal hq k n (lam - k)
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, F_v, E_v, E_v,
    show B q lam n (v k) = qn q (lam - 2 * k + n) • v k from op_v _ _, map_smul, E_v]
  by_cases h : n ≤ k
  · rw [if_pos (by omega), if_pos h, show k + 1 - (n + 1) = k - n by omega, Finset.prod_range_succ, Finset.prod_range_succ']
    split_ifs with h1
    · rw [map_smul, F_v, show k - (n + 1) + 1 = k - n by omega, ← sub_smul, smul_smul]
      congr 1; push_cast
      linear_combination (norm := ring_nf) (∏ j ∈ Finset.range n, qn q (lam - k + n - j)) * e3
    · rw [gb_lt q (by omega : k < n + 1)] at e3
      rw [map_zero, sub_zero, smul_smul]
      congr 1; push_cast
      linear_combination (norm := ring_nf) (∏ j ∈ Finset.range n, qn q (lam - k + n - j)) * e3
  · rw [if_neg (by omega), if_neg (by omega), if_neg h, map_zero, smul_zero, sub_zero]

lemma v_pow (k : ℕ) : v k = (F ^ k) (v 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ← ih, F_v]

lemma rel_KF (hq : q ≠ 0) (lam : ℤ) : K q lam ∘ₗ F = q ^ (-2 : ℤ) • (F ∘ₗ K q lam) := by
  refine op_ext fun k => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, F_v, K_v, K_v, map_smul, F_v, smul_smul, ← zpow_add₀ hq]
  congr 2
  push_cast
  ring

lemma rel_KE (hq : q ≠ 0) (lam : ℤ) (n : ℕ) : K q lam ∘ₗ E q lam n = q ^ (2 * n) • (E q lam n ∘ₗ K q lam) := by
  refine op_ext fun k => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, K_v, map_smul, E_v]
  split_ifs with h
  · rw [map_smul, K_v, smul_smul, smul_smul, smul_smul, show lam - 2 * ((k - n : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) + (lam - 2 * k) by
      push_cast [Nat.cast_sub h]; ring, zpow_add₀ hq, zpow_natCast]
    congr 1
    ring
  · simp

/-- The submodule of vectors with zero coordinates up to r. -/
def Nn (r : ℤ) : Submodule ℂ M where
  carrier := {x | ∀ k : ℕ, (k : ℤ) ≤ r → x k = 0}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := rfl
  smul_mem' c x hx k hk := by simp [hx k hk]

lemma op_mem (f : ℕ → M) (W : Submodule ℂ M) (x : M) (h : ∀ k, x k ≠ 0 → f k ∈ W) : op f x ∈ W := by
  simp only [op, Finsupp.lsum_apply, Finsupp.sum]
  exact W.sum_mem fun k hk => W.smul_mem _ (h k (Finsupp.mem_support_iff.1 hk))

lemma v_mem {r : ℤ} {k : ℕ} (h : r < k) : v k ∈ Nn r := fun j hj => Finsupp.single_apply_eq_zero.2 fun e => by omega

lemma sub_N (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (lam : ℤ) : IsSub q lam (Nn (lam % l)) := by
  refine ⟨fun x hx => op_mem _ _ _ fun k hk => v_mem (not_le.1 fun h => hk (hx k (by omega))),
    fun n x hx => op_mem _ _ _ fun k hk => ?_, fun x hx k j hj => Finsupp.single_apply_eq_zero.2 (by rintro rfl; exact hx _ hj)⟩
  have h1 : lam % l < k := not_le.1 fun h => hk (hx k h)
  split_ifs with hnk
  · by_cases h : lam % l < ((k - n : ℕ) : ℤ)
    · exact Submodule.smul_mem _ _ (v_mem h)
    · simp [prod_zero hq ho hl (lam - k) n (lam - lam % l) Int.dvd_self_sub_emod (by omega) (by omega)]
  · exact zero_mem _

lemma max_N (hq : q ≠ 0) (ho : orderOf (q ^ 2) = l) (hl : 2 ≤ l) (lam : ℤ) (W : Submodule ℂ M) (hW : IsSub q lam W) (ht : W ≠ ⊤) :
    W ≤ Nn (lam % l) := by
  intro x hx k hk
  by_contra hne
  have hl0 : (0 : ℤ) < l := by omega
  have e2 := Int.emod_lt_of_pos lam hl0
  have h1 : v k ∈ W := by simpa [v, hne] using W.smul_mem (x k)⁻¹ (hW.2.2 x hx k)
  have h0 : v 0 ∈ W := by
    have h2 := hW.2.1 k _ h1
    rw [E_v, if_pos le_rfl, gb_self, one_mul, Nat.sub_self] at h2
    refine (W.smul_mem_iff ?_).1 h2
    refine Finset.prod_ne_zero_iff.2 fun j hj h3 => ?_
    obtain ⟨c, hc⟩ := (qn_zero_iff hq ho hl _).1 h3
    have := Finset.mem_range.1 hj
    have : lam % l = j := ((Int.ediv_emod_unique (q := c) hl0).2 ⟨by linarith, by omega, by omega⟩).2
    omega
  have hall : ∀ j, v j ∈ W := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih => exact F_v j ▸ hW.1 _ ih
  exact ht (eq_top_iff.2 fun y _ => Finsupp.induction_linear y (zero_mem _) (fun _ _ => add_mem) fun j c => by
    simpa [v] using W.smul_mem c (hall j))

end OMA.P_arxiv_1810_09054

open OMA.P_arxiv_1810_09054 OMA.S_arxiv_1810_09054 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09054.main := by
  intro q l hq ho hl lam
  refine ⟨⟨op_ext fun k => by simp [E_v, gb_zero'], v_pow, rel_KF hq lam, rel_KE hq lam, rel_EE hq lam, rel_EF hq lam⟩,
    singular hq ho hl lam, Nn (lam % l), fun x => Iff.rfl, sub_N hq ho hl lam, fun h => ?_, max_N hq ho hl lam⟩
  simpa [v] using (h ▸ Submodule.mem_top : v 0 ∈ Nn (lam % l)) 0 (Int.emod_nonneg _ (by omega))
