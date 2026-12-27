import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R3

-- Reduction oeis-a351871.R1.H2.R1.H2.R3.H2.R2 of step oeis-a351871.R1.H2.R1.H2.R3.H2
-- Credit: @LiamQuatrevaux

/-!
# Unit-gcd ray case with small period removed

For period three, the homogeneous recurrence forces the product of the two
nonunit gcds minus one relations to be four, leaving only the patterns
(2,5), (3,3) and (5,2); in each case the affine equations contradict
integrality of the gcd values.  The remaining period at least four cases are
split according to whether an odd phase gcd exceeds one.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2

private lemma unit0_contra
    (b0 b1 b2 b3 b4 v0 v1 v2 v3 v4 : ℕ)
    (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hv0 : v0 ≠ 0)
    (he0 : Even v0) (he1 : Even v1) (he2 : Even v2)
    (he3 : Even v3) (he4 : Even v4)
    (hb3 : b3 = b0 + v0) (hb4 : b4 = b1 + v1)
    (hv3 : v3 = v0) (hv4 : v4 = v1)
    (h0b : (b0.gcd b1) * b2 = (b0.gcd b1)^2 + b0 + b1)
    (h0v : (b0.gcd b1) * v2 = v0 + v1)
    (h1b : (b1.gcd b2) * b3 = (b1.gcd b2)^2 + b1 + b2)
    (h1v : (b1.gcd b2) * v3 = v1 + v2)
    (h2b : (b2.gcd b3) * b4 = (b2.gcd b3)^2 + b2 + b3)
    (h2v : (b2.gcd b3) * v4 = v2 + v3)
    (hu : b0.gcd b1 = 1) : False := by
  have hg0 : b0.gcd b1 = 1 := hu
  have hv2 : v2 = v0 + v1 := by
    have h := h0v
    rw [hg0, one_mul] at h
    exact h
  have hb2eq : b2 = 1 + b0 + b1 := by
    have h := h0b
    rw [hg0] at h
    norm_num at h
    exact h
  have hv1pos : 0 < v1 := by
    by_contra h
    have hz : v1 = 0 := by omega
    have h2 := h2v
    rw [hv4, hz, Nat.mul_zero] at h2
    rw [hv3, hv2, hz] at h2
    omega
  set g1 := b1.gcd b2 with hg1def
  set g2 := b2.gcd b3 with hg2def
  have h1v' : g1 * v0 = v1 + v2 := by
    have := h1v; rw [hv3] at this; exact this
  have h2v' : g2 * v1 = v2 + v0 := by
    have := h2v; rw [hv4, hv3] at this; exact this
  have hg1pos : 0 < g1 := Nat.gcd_pos_of_pos_left _ hb1
  have hg2pos : 0 < g2 := Nat.gcd_pos_of_pos_left _ hb2
  have hg1ne : g1 ≠ 1 := by
    intro h
    have := h1v'
    rw [h, one_mul, hv2] at this
    omega
  have hg2ne : g2 ≠ 1 := by
    intro h
    have := h2v'
    rw [h, one_mul, hv2] at this
    omega
  have hg1ge : 2 ≤ g1 := by omega
  have hg2ge : 2 ≤ g2 := by omega
  set a := g1 - 1 with hadef
  set b := g2 - 1 with hbdef
  have hapos : 0 < a := by omega
  have hbpos : 0 < b := by omega
  have haeq : a * v0 = 2 * v1 := by
    have h : g1 * v0 = v0 + 2 * v1 := by
      rw [hv2] at h1v'
      omega
    calc a * v0 = (g1 - 1) * v0 := rfl
      _ = g1 * v0 - v0 := by rw [Nat.sub_mul, one_mul]
      _ = 2 * v1 := by omega
  have hbeq : b * v1 = 2 * v0 := by
    have h : g2 * v1 = 2 * v0 + v1 := by
      have := h2v'
      rw [hv2] at this
      omega
    calc b * v1 = (g2 - 1) * v1 := rfl
      _ = g2 * v1 - v1 := by rw [Nat.sub_mul, one_mul]
      _ = 2 * v0 := by omega
  have hprod : a * b = 4 := by
    have hpos : 0 < v0 * v1 := Nat.mul_pos (Nat.pos_of_ne_zero hv0) hv1pos
    have hm : (a * b) * (v0 * v1) = 4 * (v0 * v1) := by
      calc (a * b) * (v0 * v1)
          = (a * v0) * (b * v1) := by ring
        _ = (2 * v1) * (2 * v0) := by rw [haeq, hbeq]
        _ = 4 * (v0 * v1) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hm
  have hle_a : a ≤ 4 := by
    have hb1 : 1 ≤ b := by omega
    have := Nat.mul_le_mul_left a hb1
    simpa [hprod] using this
  have hle_b : b ≤ 4 := by
    have ha1 : 1 ≤ a := by omega
    have := Nat.mul_le_mul_right b ha1
    simpa [hprod, mul_comm] using this
  have hcases : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 2) ∨ (a = 4 ∧ b = 1) := by
    interval_cases a <;> omega
  have h1b' : g1 * b3 = g1^2 + b1 + b2 := h1b
  have h2b' : g2 * b4 = g2^2 + b2 + b3 := h2b
  rcases hcases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hg1 : g1 = 2 := by omega
    have hg2 : g2 = 5 := by omega
    rw [hg1] at h1b' h1v'
    rw [hg2] at h2b' h2v'
    rw [hb3] at h1b'
    rw [hb4, hb3] at h2b'
    rw [hv2] at h1v'
    omega
  · have hg1 : g1 = 3 := by omega
    have hg2 : g2 = 3 := by omega
    rw [hg1] at h1b' h1v'
    rw [hg2] at h2b' h2v'
    rw [hb3] at h1b'
    rw [hb4, hb3] at h2b'
    have hveq : v0 = v1 := by
      rw [hv2] at h1v'
      omega
    have hv04 : v0 = 4 := by
      have h1 := h1b'
      have h2 := h2b'
      have h0 := hb2eq
      rw [hveq] at h2v'
      omega
    have hb1eq : b1 = b0 + 1 := by
      have h2 := h2b'
      have h0 := hb2eq
      have hv := hv2
      omega
    have hb2eq2 : b2 = 2 * b1 := by
      have h0 := hb2eq
      omega
    have hb1dvd : b1 ∣ b2 := ⟨2, by omega⟩
    have hg1eqb1 : g1 = b1 := by
      rw [hg1def]
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_left _ _
      · exact Nat.dvd_gcd (Nat.dvd_refl _) hb1dvd
    have hb1eq3 : b1 = 3 := by omega
    have hb2six : b2 = 6 := by omega
    have hb3six : b3 = 6 := by
      have h := hb3
      omega
    have hg2eq : g2 = 6 := by
      rw [hg2def, hb2six, hb3six]
      norm_num
    omega
  · have hg1 : g1 = 5 := by omega
    have hg2 : g2 = 2 := by omega
    rw [hg1] at h1b' h1v'
    rw [hg2] at h2b' h2v'
    rw [hb3] at h1b'
    rw [hb4, hb3] at h2b'
    rw [hv2] at h1v' h2v'
    omega

-- Hypotheses: the unit case with period at least four, split by odd gcds.
def H1 : Prop :=
  ∀ (P : ℕ) (b v : ℕ → ℕ), 4 ≤ P → 0 < P →
    (∀ i ≤ P + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b P = b 0 + v 0 → b (P + 1) = b 1 + v 1 → v P = v 0 → v (P + 1) = v 1 →
    (∀ i ≤ P + 1, Even (v i)) →
    (∃ i < P, (b i).gcd (b (i + 1)) = 1) →
    (∃ i < P, Odd ((b i).gcd (b (i + 1))) ∧ (b i).gcd (b (i + 1)) ≠ 1) →
    (∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

def H2 : Prop :=
  ∀ (P : ℕ) (b v : ℕ → ℕ), 4 ≤ P → 0 < P →
    (∀ i ≤ P + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b P = b 0 + v 0 → b (P + 1) = b 1 + v 1 → v P = v 0 → v (P + 1) = v 1 →
    (∀ i ≤ P + 1, Even (v i)) →
    (∃ i < P, (b i).gcd (b (i + 1)) = 1) →
    (∀ i < P, (b i).gcd (b (i + 1)) = 1 ∨ Even ((b i).gcd (b (i + 1)))) →
    (∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

/-- Period three with unit gcd at phase one. -/
def H3 : Prop :=
  ∀ (b v : ℕ → ℕ), 3 ≤ 3 → 0 < 3 →
    (∀ i ≤ 3 + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b 3 = b 0 + v 0 → b 4 = b 1 + v 1 → v 3 = v 0 → v 4 = v 1 →
    (∀ i ≤ 3 + 1, Even (v i)) →
    (b 1).gcd (b 2) = 1 →
    (∀ i < 3, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

/-- Period three with unit gcd at phase two. -/
def H4 : Prop :=
  ∀ (b v : ℕ → ℕ), 3 ≤ 3 → 0 < 3 →
    (∀ i ≤ 3 + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b 3 = b 0 + v 0 → b 4 = b 1 + v 1 → v 3 = v 0 → v 4 = v 1 →
    (∀ i ≤ 3 + 1, Even (v i)) →
    (b 2).gcd (b 3) = 1 →
    (∀ i < 3, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_oeis_a351871_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 heven hunit hrec
  by_cases hv0 : v 0 = 0
  · exact hv0
  · by_cases hP3eq : P = 3
    · subst P
      have hp0 := hpos 0 (by omega)
      have hp1 := hpos 1 (by omega)
      have hp2 := hpos 2 (by omega)
      have h0 := hrec 0 (by omega)
      have h1 := hrec 1 (by omega)
      have h2 := hrec 2 (by omega)
      dsimp only at h0 h1 h2
      have he0 := heven 0 (by omega)
      have he1 := heven 1 (by omega)
      have he2 := heven 2 (by omega)
      have he3 := heven 3 (by omega)
      have he4 := heven 4 (by omega)
      by_cases hg0 : (b 0).gcd (b 1) = 1
      · exact False.elim (unit0_contra (b 0) (b 1) (b 2) (b 3) (b 4)
          (v 0) (v 1) (v 2) (v 3) (v 4) hp1 hp2 hv0 he0 he1 he2 he3 he4
          hbP hbP1 hvP hvP1 h0.1 h0.2.1 h1.1 h1.2.1 h2.1 h2.2.1 hg0)
      · by_cases hg1 : (b 1).gcd (b 2) = 1
        · exact h3 b v (by omega) (by omega) hpos hmix hbP hbP1 hvP hvP1 heven hg1 hrec
        · have hg2 : (b 2).gcd (b 3) = 1 := by
            obtain ⟨i, hi, hgi⟩ := hunit
            have hi0 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
            rcases hi0 with rfl | rfl | rfl
            · exact False.elim (hg0 hgi)
            · exact False.elim (hg1 hgi)
            · exact hgi
          exact h4 b v (by omega) (by omega) hpos hmix hbP hbP1 hvP hvP1 heven hg2 hrec
    · have hP4 : 4 ≤ P := by omega
      by_cases hodd : ∃ i, i < P ∧ Odd ((b i).gcd (b (i + 1))) ∧ (b i).gcd (b (i + 1)) ≠ 1
      · exact h1 P b v hP4 hP hpos hmix hbP hbP1 hvP hvP1 heven hunit hodd hrec
      · apply h2 P b v hP4 hP hpos hmix hbP hbP1 hvP hvP1 heven hunit
        · intro i hi
          by_cases hev : Even ((b i).gcd (b (i + 1)))
          · exact Or.inr hev
          · have hio : Odd ((b i).gcd (b (i + 1))) := Nat.not_even_iff_odd.mp hev
            by_cases hone : (b i).gcd (b (i + 1)) = 1
            · exact Or.inl hone
            · exact False.elim (hodd ⟨i, hi, hio, hone⟩)
        · exact hrec

end OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2
