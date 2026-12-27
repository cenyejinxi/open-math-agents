import OMAStatements.S_tcs500_7225_pzk_versus_szk

section
open OMA.S_tcs500_7225_pzk_versus_szk

lemma pzkZ {α : Type*} [Fintype α] (p q : α → ℚ) : tvDist p q = 0 ↔ p = q := by
  simp [tvDist, Finset.sum_eq_zero_iff_of_nonneg, sub_eq_zero, funext_iff]

lemma pzkP {α β : Type*} [Fintype α] [Fintype β] {p : α → ℚ} {q : β → ℚ}
    (hp : IsProbDist p) (hq : IsProbDist q) : IsProbDist (prodDist p q) :=
  ⟨fun _ => mul_nonneg (hp.1 _) (hq.1 _),
    by simp [prodDist, Fintype.sum_prod_type, ← Finset.mul_sum, hp.2, hq.2]⟩

lemma pzkM {α : Type*} [Fintype α] {f g : α → ℚ} (hf : IsProbDist f) (hg : IsProbDist g) :
    IsProbDist fun x => 1 / 2 * (f x + g x) :=
  ⟨fun x => mul_nonneg (by norm_num) (add_nonneg (hf.1 x) (hg.1 x)),
    by rw [← Finset.mul_sum, Finset.sum_add_distrib, hf.2, hg.2]; norm_num⟩

lemma pzkG {n : ℕ} (τ σ : Equiv.Perm (Fin n)) (G : GraphMat n) :
    permuteGraph (τ * σ) G = permuteGraph τ (permuteGraph σ G) := rfl

lemma pzkI {n : ℕ} (f : Equiv.Perm (Fin n) → Bool → GraphMat n × Bool × Equiv.Perm (Fin n)) :
    IsProbDist fun t => 1 / (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℚ)) *
      ∑ ρ, ∑ b, if t = f ρ b then 1 else 0 := by
  refine ⟨fun t => by positivity, ?_⟩
  simp_rw [← Fintype.sum_prod_type']
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp
  field_simp

theorem OMA.solution : type_of% @OMA.S_tcs500_7225_pzk_versus_szk.main := by
  refine ⟨fun _ _ _ _ p q K hp hq hK => ⟨by unfold tvDist; positivity, ?_, pzkZ p q,
      ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) ((hK x).1 y), ?_⟩, ?_⟩,
    fun _ _ _ _ _ _ ⟨sim, h⟩ => ⟨sim, fun x hx => (h x hx).1,
      fun k => ⟨0, fun x hx _ => by rw [(h x hx).2]; positivity⟩⟩,
    fun _ _ _ _ p q p₂ q₂ hp hq hp₂ hq₂ =>
      ⟨pzkM (pzkP hp hp) (pzkP hq hq), pzkM (pzkP hp hq) (pzkP hq hp), ?_, pzkP hp hp₂, ?_⟩,
    fun _ A B => ⟨fun σ hσ => ⟨fun ρ => ?_, pzkI _, pzkI _, (pzkZ _ _).2 ?_⟩, fun hno H resp => ?_⟩⟩
  · have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => abs_sub (p x) (q x)
    simp only [abs_of_nonneg, hp.1, hq.1, Finset.sum_add_distrib, hp.2, hq.2] at this
    unfold tvDist; linarith
  · unfold pushKernel; rw [Finset.sum_comm]; simp [← Finset.mul_sum, (hK _).2, hp.2]
  · have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      Finset.abs_sum_le_sum_abs (fun x => (p x - q x) * K x y) Finset.univ
    rw [Finset.sum_comm] at this
    simp only [↓abs_mul, abs_of_nonneg ((hK _).1 _), ← Finset.mul_sum, (hK _).2, mul_one, sub_mul,
      Finset.sum_sub_distrib] at this
    unfold tvDist pushKernel; linarith
  · have h x y : |xorEven p q (x, y) - xorOdd p q (x, y)| = 1 / 2 * (|p x - q x| * |p y - q y|) := by
      rw [← abs_mul, ← abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2), ← abs_mul]
      simp only [xorEven, xorOdd]; congr 1; ring
    simp only [tvDist, Fintype.sum_prod_type, h, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  · have h x y : |p x * p₂ y - q x * q₂ y| ≤ |p x - q x| * p₂ y + q x * |p₂ y - q₂ y| :=
      (abs_sub_le _ (q x * p₂ y) _).trans_eq (by
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hp₂.1 y), abs_of_nonneg (hq.1 x)])
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h x y
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp₂.2, hq.2, mul_one,
      one_mul] at this
    simp only [tvDist, prodDist, Fintype.sum_prod_type]; linarith
  · rw [gmwAcceptProb, Fintype.sum_bool]; norm_num [← hσ, ← pzkG, mul_assoc, Equiv.Perm.symm_mul]
  · funext t
    simp only [gmwRealDist, gmwSimDist, Fintype.sum_bool, Finset.sum_add_distrib]
    congr 2
    exact Fintype.sum_equiv (Equiv.mulRight σ.symm) _ _ fun ρ => by
      simp [← hσ, ← pzkG, mul_assoc, Equiv.Perm.symm_mul]
  · rw [gmwAcceptProb, Fintype.sum_bool]
    by_cases h1 : permuteGraph (resp true) B = H <;>
      by_cases h0 : permuteGraph (resp false) A = H <;> simp [h1, h0]
    exact (hno ⟨(resp true).symm * resp false, by rw [pzkG, h0, ← h1, ← pzkG, Equiv.Perm.symm_mul]; rfl⟩).elim

end
