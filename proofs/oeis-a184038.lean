import OMAStatements.S_oeis_a184038


/-!
A184038: arrays with n+1 rows of width 9 over 4 values, all 2 X 2 blocks with the same four values. Write e(p) for the
pairs of neighbours in a row p. The blocks are the same exactly when the first two rows p, q fit together (R p q) and
every row has the same pairs as the row two above it (per). So the count is the sum over fitting p, q of
N(p)^i N(q)^j, with i and j the numbers of later rows of each kind and N(p) the number of rows with the pairs of p
(seq). N(p) is 2 for the rows x, y, x, y, ... with x and y different and 1 for all others (N). The number of fitting
p, q comes from the same theorem applied to the columns (two), and this gives the closed form (card).

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a184038 PowerSeries

/-- The pairs of neighbours in a row. -/
private def e (p : Fin 9 → Fin 4) (j : Fin 8) : Multiset (Fin 4) := {p j.castSucc, p j.succ}

/-- Two rows whose blocks all have the same values. -/
private def R (p q : Fin 9 → Fin 4) : Prop := ∀ j, e p j + e q j = e p 0 + e q 0

private instance : DecidableRel R := fun p q => by unfold R; infer_instance

/-- The row x, y, x, y, ... -/
private def z (x y : Fin 4) (j : Fin 9) : Fin 4 := if j.val % 2 = 0 then x else y

private theorem per {M : Type} [AddCancelCommMonoid M] {n : ℕ} (u : Fin (n + 2) → M) :
    (∀ i : Fin (n + 1), u i.castSucc + u i.succ = u 0 + u 1) ↔ ∀ i, u i = if i.val % 2 = 0 then u 0 else u 1 := by
  constructor
  · rintro h ⟨i, hi⟩
    induction i using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more i ih _ =>
      have g := ih (by omega)
      simp only [Nat.add_mod_right] at g ⊢
      exact g ▸ add_left_cancel ((h ⟨i + 1, by omega⟩).trans ((h ⟨i, by omega⟩).symm.trans (add_comm _ _)))
  · intro h i
    rw [h i.castSucc, h i.succ]
    rcases Nat.mod_two_eq_zero_or_one i with g | g <;> simp [g, Nat.add_mod, add_comm]

private theorem seq {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (e : α → β) (r : α → α → Prop) [DecidableRel r] (n : ℕ) :
    (Finset.univ.filter fun f : Fin (n + 2) → α => r (f 0) (f 1) ∧ ∀ i, e (f i) = if i.val % 2 = 0 then e (f 0) else e (f 1)).card =
      ∑ p, ∑ q, if r p q then (Finset.univ.filter (e · = e p)).card ^ ((n + 1) / 2) * (Finset.univ.filter (e · = e q)).card ^ (n / 2) else 0 := by
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : (Fintype.piFinset fun i : Fin n => Finset.univ.filter fun x => e x = if i.val % 2 = 0 then e p else e q).card =
      (Finset.univ.filter (e · = e p)).card ^ ((n + 1) / 2) * (Finset.univ.filter (e · = e q)).card ^ (n / 2) := by
    rw [Fintype.card_piFinset]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      rcases Nat.mod_two_eq_zero_or_one n with g | g
      · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 + 1 by omega, show (n + 1) / 2 = n / 2 by omega]
        simp only [g, if_true]
        ring
      · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 by omega, show (n + 1) / 2 = n / 2 + 1 by omega]
        simp only [g, one_ne_zero, if_false]
        ring
  rw [← h, ← Finset.card_filter]
  split_ifs with o
  · refine congrArg _ (Finset.ext fun g => ?_)
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    change (_ ∧ r p q ∧ ∀ i, e ((Fin.cons p (Fin.cons q g : Fin (n + 1) → α) : Fin (n + 2) → α) i) = if i.val % 2 = 0 then e p else e q) ↔ _
    simp [Fin.forall_fin_succ, o, show ∀ i, (i + 1 + 1) % 2 = i % 2 by omega]
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun g _ k => o k.1)

private theorem pair : ∀ a b c d : Fin 4, ({a, b} : Multiset (Fin 4)) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by decide +kernel

private theorem same {p r : Fin 9 → Fin 4} (h : e r = e p) (h0 : r 0 = p 0) : r = p := by
  refine funext fun ⟨i, hi⟩ => ?_
  induction i with
  | zero => exact h0
  | succ i ih =>
    have := (pair _ _ _ _).1 (congrFun h ⟨i, by omega⟩)
    have := ih (by omega)
    simp only [Fin.castSucc_mk, Fin.succ_mk] at *
    grind

private theorem swap {p r : Fin 9 → Fin 4} (h : e r = e p) (h0 : r 0 ≠ p 0) : p 0 ≠ p 1 ∧ p = z (p 0) (p 1) ∧ r = z (p 1) (p 0) := by
  have h1 : r 0 = p 1 := ((pair _ _ _ _).1 (congrFun h 0)).elim (fun k => absurd k.1 h0) (·.1)
  have k (i : ℕ) (hi : i < 9) : p ⟨i, hi⟩ = z (p 0) (p 1) ⟨i, hi⟩ ∧ r ⟨i, hi⟩ = z (p 1) (p 0) ⟨i, hi⟩ := by
    induction i with
    | zero => exact ⟨rfl, h1⟩
    | succ i ih =>
      have := (pair _ _ _ _).1 (congrFun h ⟨i, by omega⟩)
      have := ih (by omega)
      have : i % 2 = 0 ∧ (i + 1) % 2 = 1 ∨ i % 2 = 1 ∧ (i + 1) % 2 = 0 := by omega
      simp only [Fin.castSucc_mk, Fin.succ_mk, z] at *
      grind
  exact ⟨fun g => h0 (h1.trans g.symm), funext fun i => (k i i.2).1, funext fun i => (k i i.2).2⟩

private theorem e_z (x y : Fin 4) (j) : e (z x y) j = {x, y} := by
  rcases Nat.mod_two_eq_zero_or_one j with g | g <;> simp [e, z, g, Nat.add_mod]
  all_goals exact Multiset.pair_comm y x

/-- The number of rows with the same pairs as p. -/
private theorem N (p : Fin 9 → Fin 4) :
    (Finset.univ.filter (e · = e p)).card = if p 0 ≠ p 1 ∧ p = z (p 0) (p 1) then 2 else 1 := by
  split_ifs with h
  · rw [Finset.card_eq_two]
    refine ⟨p, z (p 1) (p 0), fun k => h.1 (congrFun k 0), Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun k => ?_, ?_⟩
    · by_cases g : r 0 = p 0
      · exact .inl (same k g)
      · exact .inr (swap k g).2.2
    · rintro (rfl | rfl)
      · rfl
      · rw [h.2]
        exact funext fun j => by rw [e_z, e_z]; exact Multiset.pair_comm _ _
  · refine Finset.card_eq_one.2 ⟨p, Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun k => by_contra fun g => h (have := swap k fun g' => g (same k g'); ⟨this.1, this.2.1⟩), fun k => k ▸ rfl⟩

private theorem R_z {p q : Fin 9 → Fin 4} (h : R p q) (hp : p = z (p 0) (p 1)) : q = z (q 0) (q 1) := by
  have := (per fun j : Fin (7 + 2) => ({q j} : Multiset (Fin 4))).1 fun j => by
    have := h j
    rw [hp, e_z, e_z] at this
    exact add_left_cancel this
  refine funext fun j => ?_
  have := this j
  rw [z]
  split_ifs at this ⊢ <;> exact Multiset.singleton_inj.1 this

private theorem R_comm {p q : Fin 9 → Fin 4} (h : R p q) : R q p := fun j => by rw [add_comm, h j, add_comm]

private theorem two : (∑ p, ∑ q, if R p q then 1 else 0) = 19600 := by
  have s := seq (fun v : Fin 4 × Fin 4 => ({v.1, v.2} : Multiset (Fin 4))) (fun _ _ => True) 7
  refine Eq.trans ?_ (s.trans (by decide +kernel))
  rw [Finset.card_filter, ← (Equiv.arrowProdEquivProdArrow (Fin 9) (fun _ => Fin 4) (fun _ => Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => if_congr ?_ rfl rfl
  rw [true_and]
  refine Iff.trans ?_ (per fun j : Fin (7 + 2) => ({p j, q j} : Multiset (Fin 4)))
  have (a b c d : Fin 4) : ({a, b} + {c, d} : Multiset (Fin 4)) = {a, c} + {b, d} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  exact forall_congr' fun j => iff_of_eq (congrArg₂ Eq (this _ _ _ _) (this _ _ _ _))

private theorem sum (a b : ℕ) : (∑ p, ∑ q, if R p q then ((Finset.univ.filter (e · = e p)).card ^ a * (Finset.univ.filter (e · = e q)).card ^ b : ℤ) else 0) =
    19344 + (12 * 2 ^ a + 4) * (12 * 2 ^ b + 4) := by
  have h := Fintype.sum_of_injective (fun v : (Fin 4 × Fin 4) × Fin 4 × Fin 4 => (z v.1.1 v.1.2, z v.2.1 v.2.2))
    (fun v w h => Prod.ext (Prod.ext (congrFun (congrArg Prod.fst h) 0) (congrFun (congrArg Prod.fst h) 1))
      (Prod.ext (congrFun (congrArg Prod.snd h) 0) (congrFun (congrArg Prod.snd h) 1)))
    (fun v => (if v.1.1 ≠ v.1.2 then 2 ^ a else 1) * (if v.2.1 ≠ v.2.2 then 2 ^ b else 1) - 1 : _ → ℤ)
    (fun v => if R v.1 v.2 then ((Finset.univ.filter (e · = e v.1)).card ^ a * (Finset.univ.filter (e · = e v.2)).card ^ b : ℤ) - 1 else 0)
    (fun ⟨p, q⟩ g => ?_) fun ⟨⟨x, y⟩, s, t⟩ => ?_
  · have k : (∑ p, ∑ q, if R p q then (1 : ℤ) else 0) = 19600 := by exact_mod_cast two
    have u (A : ℤ) : (∑ v : Fin 4 × Fin 4, if v.1 ≠ v.2 then A else 1) = 12 * A + 4 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, show (Finset.univ.filter fun v : Fin 4 × Fin 4 => v.1 ≠ v.2).card = 12 by decide,
        show (Finset.univ.filter fun v : Fin 4 × Fin 4 => ¬v.1 ≠ v.2).card = 4 by decide]
      simp
    have l := Finset.sum_mul_sum Finset.univ Finset.univ (fun v : Fin 4 × Fin 4 => if v.1 ≠ v.2 then (2 : ℤ) ^ a else 1) fun v : Fin 4 × Fin 4 => if v.1 ≠ v.2 then (2 : ℤ) ^ b else 1
    rw [u, u] at l
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type] at h
    dsimp only at h l
    rw [← l] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    rw [Fintype.sum_prod_type] at h
    have w (p q) : (if R p q then ((Finset.univ.filter (e · = e p)).card ^ a * (Finset.univ.filter (e · = e q)).card ^ b : ℤ) - 1 else 0) =
        (if R p q then ((Finset.univ.filter (e · = e p)).card ^ a * (Finset.univ.filter (e · = e q)).card ^ b : ℤ) else 0) - if R p q then 1 else 0 := by
      split_ifs <;> ring
    simp only [w, Finset.sum_sub_distrib] at h
    rw [k] at h
    linear_combination -h
  · dsimp only
    split_ifs with r
    · rw [N, N, if_neg, if_neg]
      · simp
      · exact fun c => g ⟨((p 0, p 1), q 0, q 1), Prod.ext (R_z (R_comm r) c.2).symm c.2.symm⟩
      · exact fun c => g ⟨((p 0, p 1), q 0, q 1), Prod.ext c.2.symm (R_z r c.2).symm⟩
    · rfl
  · have r : R (z x y) (z s t) := fun j => by simp only [e_z]
    have i (x y) : (z x y 0 ≠ z x y 1 ∧ z x y = z (z x y 0) (z x y 1)) ↔ x ≠ y := ⟨(·.1), fun h => ⟨h, rfl⟩⟩
    simp only [r, if_true, N, i]
    split_ifs <;> simp

private theorem card (n : ℕ) : (a (n + 1) : ℤ) = 9 * 2 ^ n + 3 * (2 ^ ((n + 1) / 2) + 2 ^ (n / 2)) + 1210 := by
  have c := seq e R n
  have s := sum ((n + 1) / 2) (n / 2)
  have h : a (n + 1) = (Finset.univ.filter fun f : Fin (n + 2) → Fin 9 → Fin 4 => R (f 0) (f 1) ∧ ∀ i, e (f i) = if i.val % 2 = 0 then e (f 0) else e (f 1)).card / 16 := by
    rw [a]
    refine congrArg (· / _) (congrArg _ (Finset.filter_congr fun f _ => ?_))
    have b (i : Fin (n + 1)) (j) : blk f i j = e (f i.castSucc) j + e (f i.succ) j := rfl
    have u (j) := per fun i => e (f i) j
    simp only [b]
    refine ⟨fun h => ⟨fun j => h 0 0 j 0, fun i => funext fun j => ?_⟩, fun h => ?_⟩
    · rw [(u j).1 (fun i => h i 0 j j) i]
      split_ifs <;> rfl
    · have k (i j) := ((u j).2 (fun i => by rw [h.2 i]; split_ifs <;> rfl) i).trans (h.1 j)
      exact fun i i' j j' => (k i j).trans (k i' j').symm
  have t : (2 : ℤ) ^ ((n + 1) / 2) * 2 ^ (n / 2) = 2 ^ n := by rw [← pow_add, show (n + 1) / 2 + n / 2 = n by omega]
  rw [h, c]
  push_cast
  rw [s, Int.ediv_eq_of_eq_mul_right (by norm_num)]
  linear_combination 144 * t

private def v : List ℤ := [0, 1225, 1237, 1258, 1300]

private theorem v_eq : ∀ n < 5, 0 < n → (a n : ℤ) = v[n]! := by
  rintro (_ | n) h g
  · omega
  · rw [card]
    have : n < 4 := by omega
    interval_cases n <;> norm_num [v]

private theorem a_rec (m : ℕ) : (a (m + 5) : ℚ) = 3 * a (m + 4) - 6 * a (m + 2) + 4 * a (m + 1) := by
  have : (a (m + 5) : ℤ) = 3 * a (m + 4) - 6 * a (m + 2) + 4 * a (m + 1) := by
    simp only [card, show (m + 4 + 1) / 2 = m / 2 + 2 + (m + 1) / 2 - m / 2 by omega, show (m + 4) / 2 = m / 2 + 2 by omega,
      show (m + 3) / 2 = (m + 1) / 2 + 1 by omega, show (m + 3 + 1) / 2 = m / 2 + 2 by omega, show (m + 1 + 1) / 2 = m / 2 + 1 by omega,
      show m / 2 + 2 + (m + 1) / 2 - m / 2 = (m + 1) / 2 + 2 by omega]
    ring
  exact_mod_cast this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => if n < 1 then 0 else (a n : ℚ)) * (-4 * X ^ 4 + 6 * X ^ 3 - 3 * X + 1) = 4876 * X ^ 4 - 2453 * X ^ 3 - 2438 * X ^ 2 + 1225 * X := by
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℚ) :
      coeff n ((OfNat.ofNat k : PowerSeries ℚ) * φ) = OfNat.ofNat k * coeff n φ := by
    rw [← map_ofNat C, coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℚ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  ext n
  simp only [mul_comm (mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, map_neg, neg_mul, e, x, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X, coeff_one]
  by_cases h : n < 5
  · have w (k) (hk : k < 5) : (if k < 1 then 0 else (a k : ℚ)) = ((v[k]! : ℤ) : ℚ) := by
      split_ifs with g
      · rw [show k = 0 by omega]; rfl
      · exact congrArg (Int.cast : ℤ → ℚ) (v_eq k hk (by omega))
    simp only [w _ h, w _ ((Nat.sub_le n _).trans_lt h)]
    clear w
    norm_cast
    revert n
    decide +kernel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    simp [a_rec m] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a184038.main := by
  refine ⟨?_, fun n h g => ?_, fun n g => ?_⟩
  · have := gf
    simp only [Nat.lt_one_iff] at this
    linear_combination this
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 + 1 := ⟨n / 2 - 1, by omega⟩
    have := card (2 * k + 1)
    simp only [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, Nat.add_sub_cancel] at *
    zify
    rw [this]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have := card (2 * k)
    simp only [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 3) / 2 = k + 2 by omega, show (2 * k + 1) / 2 = k by omega,
      show 2 * k / 2 = k by omega, Nat.add_sub_cancel] at *
    zify
    rw [this]
    ring
