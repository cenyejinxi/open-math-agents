import OMAReductions.R_oeis_a331729_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Adding the next Ulam number does not change any pair count up to and
including that number. In the gap above the old maximum, uniqueness
therefore first holds exactly at the new maximum.

Uses terms_shape and cand_mem from the first reduction by @perturbedmuffin.
-/

open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1 Finset

private def reps (A : Finset ℕ) (v : ℕ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = v

private lemma initial (n : ℕ) :
    (∀ x ∈ (terms n).toFinset, 0 < x ∧ x ≤ (terms n).headD 0) ∧
    2 ≤ (terms n).headD 0 ∧
    ∀ v, 1 ≤ v → v ≤ (terms n).headD 0 →
      (v ∈ (terms n).toFinset ↔ v ≤ 2 ∨ (reps (terms n).toFinset v).card = 1) := by
  induction n with
  | zero =>
    simp only [terms, List.headD_cons, List.mem_toFinset, List.mem_cons, List.not_mem_nil]
    refine ⟨fun x hx => by rcases hx with rfl | rfl | h <;> first | decide | contradiction, le_rfl, fun v hv le => ?_⟩
    omega
  | succ n ih =>
    obtain ⟨pos, two, rule⟩ := ih
    let S := (terms n).toFinset
    let A := {v : ℕ | (terms n).headD 0 < v ∧ (reps S v).card = 1}
    have ne : A.Nonempty := by
      obtain ⟨h,s,r,e,ord,hs,_⟩ := terms_shape n
      refine ⟨h+s, ?_⟩
      unfold A S reps
      rw [e]
      exact cand_mem h s r ord hs
    let t := sInf A
    have ht : (terms n).headD 0 < t ∧ (reps S t).card = 1 := Nat.sInf_mem ne
    rw [terms, List.toFinset_cons, List.headD_cons]
    change (∀ x ∈ insert t S, 0 < x ∧ x ≤ t) ∧ 2 ≤ t ∧
      ∀ v, 1 ≤ v → v ≤ t → (v ∈ insert t S ↔ v ≤ 2 ∨ (reps (insert t S) v).card = 1)
    refine ⟨?_, by omega, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · omega
      exact ⟨(pos x h).1, (pos x h).2.trans ht.1.le⟩
    intro v hv le
    have same : reps (insert t S) v = reps S v := by
      ext ⟨a,b⟩
      simp only [reps, mem_filter, mem_product, mem_insert]
      constructor
      · rintro ⟨⟨ha,hb⟩,lt,eq⟩
        have aS := ha.resolve_left (by omega)
        have := (pos a aS).1
        exact ⟨⟨aS,hb.resolve_left (by omega)⟩,lt,eq⟩
      rintro ⟨⟨ha,hb⟩,rest⟩
      exact ⟨⟨.inr ha,.inr hb⟩,rest⟩
    rw [same, mem_insert]
    by_cases small : v ≤ (terms n).headD 0
    · rw [or_iff_right (by omega : v ≠ t)]
      exact rule v hv small
    constructor
    · rintro (rfl | old)
      · exact .inr ht.2
      exact (small (pos v old).2).elim
    rintro (low | one)
    · omega
    exact .inl (le.antisymm (Nat.sInf_le (s := A) ⟨lt_of_not_ge small, one⟩))

theorem OMA.solution : OMA.R_oeis_a331729_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n N bound U v hv
  obtain ⟨lo,hi⟩ := mem_Icc.mp hv
  have eq : reps U v = reps (terms n).toFinset v := by
    ext ⟨a,b⟩
    simp only [reps, U, mem_filter, mem_product]
    grind
  change v ∈ U ↔ v ≤ 2 ∨ (reps U v).card = 1
  rw [eq, show v ∈ U ↔ v ∈ (terms n).toFinset by simp [U,hi]]
  exact (initial n).2.2 v lo (hi.trans bound)
