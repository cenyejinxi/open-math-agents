import OMAStatements.S_tcs500_4927_a_finite_quantum_gate_set_with_decision

section

open OMA.S_tcs500_4927_a_finite_quantum_gate_set_with_decision

theorem OMA.solution :
    type_of% @OMA.S_tcs500_4927_a_finite_quantum_gate_set_with_decision.main := by
  have h0 : starRingEnd ℂ invSqrt2 = invSqrt2 := by simp [invSqrt2]
  have hs : invSqrt2 ^ 2 = 2⁻¹ := by simp [invSqrt2, ← Complex.ofReal_pow]
  have hζ : zeta8 ^ 2 = Complex.I := by rw [zeta8, mul_pow, hs, add_sq, Complex.I_sq]; ring
  have hT : gateT * gateT = gateS := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gateT, gateS, Matrix.mul_apply, ← sq, hζ]
  refine ⟨fun N cs hcs => ?_,
    fun _ _ _ _ _ h ⟨c, x, A, g, p, q⟩ => ⟨c, x, A, fun y U u => h y (g y U u), p, q⟩,
    fun N cs hcs => ?_, ?_, fun n j c t u v => ⟨?_, by simp [cliffordH], ?_,
    by simp [cliffordS, CharTwo.add_cancel_right], fun h => ⟨?_,
    by simp [cliffordCNOT, h, h.symm, CharTwo.add_cancel_right]⟩⟩, hT, ?_, ?_⟩
  · have hU : IsUnitary (evalCircuit cs) := by
      induction cs with
      | nil => simp [IsUnitary, evalCircuit]
      | cons U rest ih =>
        simp only [IsUnitary, evalCircuit, Matrix.conjTranspose_mul, List.forall_mem_cons] at *
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hcs.1, Matrix.one_mul, ih hcs.2]
    refine ⟨hU, fun x₀ => ⟨fun x => Complex.normSq_nonneg _, ?_⟩⟩
    simpa [measProb, Matrix.mul_apply, Complex.normSq_apply] using
      congrArg Complex.re (congrFun (congrFun hU x₀) x₀)
  · have ⟨σ, h⟩ : IsPermMatrix (evalCircuit cs) := by
      induction cs with
      | nil => exact ⟨1, by ext i j; simp [evalCircuit, permMatrix, Matrix.one_apply, eq_comm]⟩
      | cons U rest ih =>
        obtain ⟨⟨σ, rfl⟩, h⟩ := List.forall_mem_cons.1 hcs
        obtain ⟨τ, h⟩ := ih h
        exact ⟨σ * τ, by ext i j; simp [evalCircuit, h, permMatrix, Matrix.mul_apply, mul_ite]; rfl⟩
    exact ⟨⟨σ, h⟩, fun x₀ x => by by_cases σ x₀ = x <;> simp [*, measProb, permMatrix]⟩
  · unfold IsUnitary
    and_intros <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four] <;>
      simp [gateH, gateS, gateT, gateCNOT, kron2, pauliI, pauliX, pauliY, pauliZ, zeta8, h0] <;>
      ring_nf <;> simp [hs] <;> ring
  iterate 2
    simp only [sympInner, cliffordH, cliffordS]
    exact Finset.sum_congr rfl fun i _ => by
      rcases eq_or_ne i j with rfl | h <;> simp [*] <;> ring_nf <;> reduce_mod_char
  · have e : ∀ f : Fin n → ZMod 2, ∑ i, f i = f c + f t + ∑ i ∈ (Finset.univ.erase c).erase t, f i :=
      fun f => by rw [add_assoc, Finset.add_sum_erase, Finset.add_sum_erase] <;> simp [h.symm]
    simp only [sympInner, cliffordCNOT]
    rw [e, e]
    congr 1
    · simp [h, h.symm]; ring_nf; reduce_mod_char
    · exact Finset.sum_congr rfl fun i hi => by simp_all
  · rw [show 8 = 2 * 2 * 2 from rfl, pow_mul, pow_mul, sq gateT, hT]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, gateS, Matrix.mul_apply]
  · rintro ⟨c, rfl | rfl | rfl | rfl, P, rfl | rfl | rfl | rfl, h⟩ <;>
      have := congrFun (congrFun h 1) 0 <;>
      simp [gateT, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply] at this <;>
      norm_num [this, Complex.ext_iff] at hζ

end
