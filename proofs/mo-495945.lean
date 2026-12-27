import OMAStatements.S_mo_495945
import Mathlib

/-!
# Proof of mo-495945: Gale–Stewart Determinacy and Ordinal-Ranked Long Game Determinacy
-/

namespace OMA.P_mo_495945

open OMA.S_mo_495945

variable {A Pos : Type*}

/-! ### Part 1: Gale–Stewart Open and Closed Determinacy -/

lemma playFromPrefix_succ (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) (k : ℕ) :
    playFromPrefix σ τ n₀ p (k + 1) =
      Fin.snoc (playFromPrefix σ τ n₀ p k)
        (if (n₀ + k) % 2 = 0 then σ (n₀ + k) (playFromPrefix σ τ n₀ p k)
         else τ (n₀ + k) (playFromPrefix σ τ n₀ p k)) := rfl

lemma playFromPrefix_stable (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ (i : ℕ) (hi₁ : i < n₀ + k₁) (hi₂ : i < n₀ + k₂),
      playFromPrefix σ τ n₀ p k₂ ⟨i, hi₂⟩ = playFromPrefix σ τ n₀ p k₁ ⟨i, hi₁⟩ := by
  intro k₁ k₂ hle
  induction k₂, hle using Nat.le_induction with
  | base =>
    intro i hi₁ hi₂
    rfl
  | succ m hm ih =>
    intro i hi₁ hi₂
    have hi_m : i < n₀ + m := by omega
    rw [playFromPrefix_succ]
    have hcast : (⟨i, hi₂⟩ : Fin (n₀ + (m + 1))) = Fin.castSucc ⟨i, hi_m⟩ := rfl
    rw [hcast, Fin.snoc_castSucc]
    exact ih i hi₁ hi_m

lemma playFrom_prefix_eq (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) (k : ℕ)
    (i : ℕ) (hi : i < n₀ + k) :
    playFrom σ τ n₀ p i = playFromPrefix σ τ n₀ p k ⟨i, hi⟩ := by
  unfold playFrom
  by_cases hle : i + 1 ≤ k
  · exact (playFromPrefix_stable σ τ n₀ p hle i (by omega) hi).symm
  · exact playFromPrefix_stable σ τ n₀ p (by omega : k ≤ i + 1) i hi (by omega)

/-- Appending the next move to two prefixes that agree pointwise gives prefixes that agree
pointwise. -/
lemma snoc_step (F : ∀ m, (Fin m → A) → A) {m m' : ℕ} (h : m = m') (f : Fin m → A)
    (g : Fin m' → A) (e : ∀ i (h1 : i < m) (h2 : i < m'), f ⟨i, h1⟩ = g ⟨i, h2⟩)
    (i : ℕ) (h1 : i < m + 1) (h2 : i < m' + 1) :
    (Fin.snoc f (F m f) : Fin (m + 1) → A) ⟨i, h1⟩ = (Fin.snoc g (F m' g) : Fin (m' + 1) → A) ⟨i, h2⟩ := by
  subst h
  obtain rfl : f = g := funext fun j => e j.1 j.2 j.2
  rfl

/-- Two plays from `(n₀, p)` whose strategies agree along the second play are equal. -/
lemma playFrom_congr (σ₁ σ₂ τ₁ τ₂ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A)
    (hσ : ∀ k, (n₀ + k) % 2 = 0 → σ₁ (n₀ + k) (playFromPrefix σ₂ τ₂ n₀ p k) =
      σ₂ (n₀ + k) (playFromPrefix σ₂ τ₂ n₀ p k))
    (hτ : ∀ k, (n₀ + k) % 2 ≠ 0 → τ₁ (n₀ + k) (playFromPrefix σ₂ τ₂ n₀ p k) =
      τ₂ (n₀ + k) (playFromPrefix σ₂ τ₂ n₀ p k)) :
    playFrom σ₁ τ₁ n₀ p = playFrom σ₂ τ₂ n₀ p := by
  have hpref : ∀ k, playFromPrefix σ₁ τ₁ n₀ p k = playFromPrefix σ₂ τ₂ n₀ p k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [playFromPrefix_succ, playFromPrefix_succ, ih]
      congr 1
      split_ifs with hev
      · exact hσ k hev
      · exact hτ k hev
  funext m
  unfold playFrom
  rw [hpref (m + 1)]

/-- Advancing `playFrom` by one move `(n₀, p) ↦ (n₀ + 1, Fin.snoc p a)`. -/
lemma playFrom_snoc_eq (σ τ : Strategy A) (n₀ : ℕ) (p : Fin n₀ → A) :
    let a := if n₀ % 2 = 0 then σ n₀ p else τ n₀ p
    playFrom σ τ (n₀ + 1) (Fin.snoc p a) = playFrom σ τ n₀ p := by
  intro a
  have hpref : ∀ k (i : ℕ) (h1 : i < (n₀ + 1) + k) (h2 : i < n₀ + (k + 1)),
      playFromPrefix σ τ (n₀ + 1) (Fin.snoc p a) k ⟨i, h1⟩ =
        playFromPrefix σ τ n₀ p (k + 1) ⟨i, h2⟩ := by
    intro k
    induction k with
    | zero =>
      intro i h1 h2
      rfl
    | succ k ih =>
      exact snoc_step (fun m f => if m % 2 = 0 then σ m f else τ m f) (Nat.succ_add n₀ k) _ _ ih
  funext m
  rw [playFrom_prefix_eq σ τ (n₀ + 1) (Fin.snoc p a) (m + 1) m (by omega),
    playFrom_prefix_eq σ τ n₀ p (m + 2) m (by omega)]
  exact hpref (m + 1) m (by omega) (by omega)

/-- Winning for I from position `(n₀, p)`. -/
def HasWinIFrom (P : (ℕ → A) → Prop) (n₀ : ℕ) (p : Fin n₀ → A) : Prop :=
  ∃ σ : Strategy A, ∀ τ : Strategy A, P (playFrom σ τ n₀ p)

/-- Winning for II from position `(n₀, p)`. -/
def HasWinIIFrom (P : (ℕ → A) → Prop) (n₀ : ℕ) (p : Fin n₀ → A) : Prop :=
  ∃ τ : Strategy A, ∀ σ : Strategy A, ¬ P (playFrom σ τ n₀ p)

lemma open_determinacy [Nonempty A] (P : (ℕ → A) → Prop) (hopen : IsOpenPayoff P) :
    IsDetermined P := by
  inhabit A
  by_cases hwinI : HasWinIFrom P 0 Fin.elim0
  · exact Or.inl hwinI
  · right
    -- If `¬ HasWinIFrom P n p` and `n % 2 = 0`, then for every move `a`, `¬ HasWinIFrom P (n + 1) (Fin.snoc p a)`.
    have h_even_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 = 0 →
        ¬ HasWinIFrom P n p → ∀ a : A, ¬ HasWinIFrom P (n + 1) (Fin.snoc p a) := by
      intro n p hev hno a ⟨σ', hσ'⟩
      apply hno
      let σ : Strategy A := fun m q => if m = n then a else σ' m q
      refine ⟨σ, fun τ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_pos hev] at hstep
      have hσn : σ n p = a := by simp [σ]
      rw [hσn] at hstep
      rw [← hstep, playFrom_congr σ σ' τ τ (n + 1) (Fin.snoc p a) (fun k _ => if_neg (by omega))
        fun _ _ => rfl]
      exact hσ' τ
    -- If `¬ HasWinIFrom P n p` and `n % 2 ≠ 0`, then there exists a move `b` with `¬ HasWinIFrom P (n + 1) (Fin.snoc p b)`.
    have h_odd_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 ≠ 0 →
        ¬ HasWinIFrom P n p → ∃ b : A, ¬ HasWinIFrom P (n + 1) (Fin.snoc p b) := by
      intro n p hodd hno
      by_contra hall
      push Not at hall
      choose σ_fam hσ_fam using hall
      let σ : Strategy A := fun m q =>
        if hm : n < m then σ_fam (q ⟨n, hm⟩) m q else default
      apply hno
      refine ⟨σ, fun τ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_neg hodd] at hstep
      set b := τ n p
      rw [← hstep, playFrom_congr σ (σ_fam b) τ τ (n + 1) (Fin.snoc p b) (fun k _ => by
        simp [σ, show n < n + 1 + k by omega, (playFromPrefix_stable (σ_fam b) τ (n + 1)
          (Fin.snoc p b) k.zero_le n (by omega) (by omega)).trans (Fin.snoc_last _ _)])
        fun _ _ => rfl]
      exact hσ_fam b τ
    -- Define Player II's winning strategy `τ₀`.
    let τ₀ : Strategy A := fun n p => Classical.epsilon fun b => ¬ HasWinIFrom P (n + 1) (Fin.snoc p b)
    refine ⟨τ₀, fun σ hP => ?_⟩
    have hinv : ∀ n, ¬ HasWinIFrom P (0 + n) (playFromPrefix σ τ₀ 0 Fin.elim0 n) := by
      intro n
      induction n with
      | zero => exact hwinI
      | succ n ih =>
        rw [playFromPrefix_succ]
        split_ifs with hev
        · exact h_even_step (0 + n) _ hev ih _
        · exact Classical.epsilon_spec (h_odd_step (0 + n) _ hev ih)
    obtain ⟨N, hN⟩ := hopen _ hP
    apply hinv N
    refine ⟨σ, fun τ => ?_⟩
    apply hN
    intro k hk
    rw [playFrom_prefix_eq _ τ (0 + N) _ 0 k (by omega)]
    exact (playFrom_prefix_eq σ τ₀ 0 Fin.elim0 N k (by omega)).symm

lemma closed_determinacy [Nonempty A] (P : (ℕ → A) → Prop) (hclosed : IsClosedPayoff P) :
    IsDetermined P := by
  inhabit A
  by_cases hwinII : HasWinIIFrom P 0 Fin.elim0
  · exact Or.inr hwinII
  · left
    have h_odd_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 ≠ 0 →
        ¬ HasWinIIFrom P n p → ∀ b : A, ¬ HasWinIIFrom P (n + 1) (Fin.snoc p b) := by
      intro n p hodd hno b ⟨τ', hτ'⟩
      apply hno
      let τ : Strategy A := fun m q => if m = n then b else τ' m q
      refine ⟨τ, fun σ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_neg hodd] at hstep
      have hτn : τ n p = b := by simp [τ]
      rw [hτn] at hstep
      rw [← hstep, playFrom_congr σ σ τ τ' (n + 1) (Fin.snoc p b) (fun _ _ => rfl)
        fun k _ => if_neg (by omega)]
      exact hτ' σ
    have h_even_step : ∀ (n : ℕ) (p : Fin n → A), n % 2 = 0 →
        ¬ HasWinIIFrom P n p → ∃ a : A, ¬ HasWinIIFrom P (n + 1) (Fin.snoc p a) := by
      intro n p hev hno
      by_contra hall
      push Not at hall
      choose τ_fam hτ_fam using hall
      let τ : Strategy A := fun m q =>
        if hm : n < m then τ_fam (q ⟨n, hm⟩) m q else default
      apply hno
      refine ⟨τ, fun σ => ?_⟩
      have hstep := playFrom_snoc_eq σ τ n p
      dsimp only at hstep
      rw [if_pos hev] at hstep
      set a := σ n p
      rw [← hstep, playFrom_congr σ σ τ (τ_fam a) (n + 1) (Fin.snoc p a) (fun _ _ => rfl)
        fun k _ => by
          simp [τ, show n < n + 1 + k by omega, (playFromPrefix_stable σ (τ_fam a) (n + 1)
            (Fin.snoc p a) k.zero_le n (by omega) (by omega)).trans (Fin.snoc_last _ _)]]
      exact hτ_fam a σ
    let σ₀ : Strategy A := fun n p => Classical.epsilon fun a => ¬ HasWinIIFrom P (n + 1) (Fin.snoc p a)
    refine ⟨σ₀, fun τ => ?_⟩
    by_contra hnotP
    have hinv : ∀ n, ¬ HasWinIIFrom P (0 + n) (playFromPrefix σ₀ τ 0 Fin.elim0 n) := by
      intro n
      induction n with
      | zero => exact hwinII
      | succ n ih =>
        rw [playFromPrefix_succ]
        split_ifs with hev
        · exact Classical.epsilon_spec (h_even_step (0 + n) _ hev ih)
        · exact h_odd_step (0 + n) _ hev ih _
    obtain ⟨N, hN⟩ := hclosed _ hnotP
    apply hinv N
    refine ⟨τ, fun σ => ?_⟩
    apply hN
    intro k hk
    rw [playFrom_prefix_eq σ _ (0 + N) _ 0 k (by omega)]
    exact (playFrom_prefix_eq σ₀ τ 0 Fin.elim0 N k (by omega)).symm

/-! ### Part 2: Transfinite Ordinal-Ranked Long Game Determinacy -/

lemma ranked_not_both (G : RankedGame Pos) :
    ∀ p σ τ, ¬ (WinsFromI G σ p ∧ WinsFromII G τ p) := by
  intro p
  induction p using (InvImage.wf G.rank Ordinal.lt_wf).induction with
  | h p ih =>
    intro σ τ ⟨hI, hII⟩
    rw [WinsFromI, WellFounded.fix_eq] at hI
    rw [WinsFromII, WellFounded.fix_eq] at hII
    split_ifs at hI hII
    · obtain ⟨h, hI⟩ := hI
      exact ih (σ p) (G.rank_lt h) σ τ ⟨hI, hII _ h⟩
    · obtain ⟨h, hII⟩ := hII
      exact ih (τ p) (G.rank_lt h) σ τ ⟨hI _ h, hII⟩
    · exact hII hI

/-- Game value for Player I defined by well-founded recursion on `G.rank`. -/
noncomputable def ValueI (G : RankedGame Pos) : Pos → Prop :=
  WellFounded.fix (InvImage.wf G.rank Ordinal.lt_wf) fun p ih =>
    open Classical in
    if ∃ q, G.step p q then
      if G.turnI p then
        ∃ q, ∃ h : G.step p q, ih q (G.rank_lt h)
      else
        ∀ q (h : G.step p q), ih q (G.rank_lt h)
    else
      G.payoffI p

lemma ranked_positional_determinacy (G : RankedGame Pos) :
    ∃ σ₀ τ₀ : Pos → Pos, ∀ p : Pos, WinsFromI G σ₀ p ∨ WinsFromII G τ₀ p := by
  let σ₀ : Pos → Pos := fun p => @Classical.epsilon _ ⟨p⟩ fun q => ∃ _ : G.step p q, ValueI G q
  let τ₀ : Pos → Pos := fun p => @Classical.epsilon _ ⟨p⟩ fun q => G.step p q ∧ ¬ ValueI G q
  have hI : ∀ x, ValueI G x → WinsFromI G σ₀ x := by
    intro x
    induction x using (InvImage.wf G.rank Ordinal.lt_wf).induction with
    | h x ih =>
      intro hv
      rw [ValueI, WellFounded.fix_eq] at hv
      rw [WinsFromI, WellFounded.fix_eq]
      split_ifs at hv ⊢
      · obtain ⟨h1, h2⟩ := Classical.epsilon_spec hv
        exact ⟨h1, ih _ (G.rank_lt h1) h2⟩
      · exact fun q hq => ih q (G.rank_lt hq) (hv q hq)
      · exact hv
  have hII : ∀ x, ¬ ValueI G x → WinsFromII G τ₀ x := by
    intro x
    induction x using (InvImage.wf G.rank Ordinal.lt_wf).induction with
    | h x ih =>
      intro hv
      rw [ValueI, WellFounded.fix_eq] at hv
      rw [WinsFromII, WellFounded.fix_eq]
      split_ifs at hv ⊢
      · exact fun q hq => ih q (G.rank_lt hq) fun h => hv ⟨q, hq, h⟩
      · push Not at hv
        obtain ⟨h1, h2⟩ := Classical.epsilon_spec hv
        exact ⟨h1, ih _ (G.rank_lt h1) h2⟩
      · exact hv
  exact ⟨σ₀, τ₀, fun p => (em _).imp (hI p) (hII p)⟩

end OMA.P_mo_495945

theorem OMA.solution : type_of% @OMA.S_mo_495945.main :=
  ⟨fun _ _ P => ⟨fun ⟨⟨σ, h⟩, τ, g⟩ => g σ (h τ), OMA.P_mo_495945.open_determinacy P,
      OMA.P_mo_495945.closed_determinacy P⟩,
    fun _ G => ⟨OMA.P_mo_495945.ranked_not_both G, OMA.P_mo_495945.ranked_positional_determinacy G⟩⟩
