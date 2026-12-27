import OMAStatements.S_mse_3775949
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

-- Problem: What are the currently conjectures around symmetric group?
-- Upstream: formal-conjectures statements/mse-3775949.lean:0 (declaration OMA.S_mse_3775949.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://math.stackexchange.com/questions/3775949 (Lazare, CC BY-SA)
-- Background: Driscoll–Furst (1987) on bounded cycles, Chervov et al.
-- arXiv:2509.19162 on sharper bounds, Bucić–He–Kučerák 2612.04299v2.
-- Crux: two expansion rounds gain at least three points unless finished.
-- Sort two fresh points by conjugating a transport on the old region.
-- In the other direction each consecutive triple changes at most two inversions.

namespace OMA.S_mse_3775949
open Equiv Equiv.Perm Finset
variable {n : ℕ} {T : System3 n} {U R : Finset (Fin n)}
  {a b c x y z : Fin n} {i j k : ℕ} {p q : Perm (Fin n)}

private theorem cyc (H : Triangles T) (e : T a b c) : T b c a :=
  (H a b c e).2.2.2.1

private theorem flip3 (H : Triangles T) (e : T a b c) : T c b a :=
  (H a b c e).2.2.2.2

private theorem rev3 (H : Triangles T) (e : T a b c) : T a c b :=
  cyc H (cyc H (flip3 H e))

private theorem first (H : Triangles T) (e : T a b c) :
    turn a b c a = b := by
  obtain ⟨ab,_,ca,_,_⟩ := H a b c e
  simp [turn,swap_apply_of_ne_of_ne ab ca.symm]

private theorem middle (H : Triangles T) (e : T a b c) :
    turn a b c b = c := by
  obtain ⟨_,bc,ca,_,_⟩ := H a b c e
  simp [turn,swap_apply_of_ne_of_ne ca bc.symm]

private theorem outside (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) :
    turn a b c x = x := by
  simp [turn,swap_apply_of_ne_of_ne xa xb,swap_apply_of_ne_of_ne xb xc]

private theorem evenWord (H : Triangles T) (w : Word T p i) : sign p = 1 := by
  induction w with
  | one => exact map_one _
  | @step a b c e =>
    obtain ⟨ab,bc,_,_,_⟩ := H a b c e
    simp [turn,sign_swap ab,sign_swap bc]
  | mul _ _ i j => rw [map_mul,i,j,mul_one]
  | more _ _ i => exact i

private def On (U : Finset (Fin n)) (p : Perm (Fin n)) :=
  ∀ x, x ∉ U → p x = x

private theorem stays (h : On U p) (m : x ∈ U) : p x ∈ U := by
  by_contra v
  exact v ((p.injective (h (p x) v)).symm ▸ m)

private theorem On.mul (u : On U p) (v : On U q) : On U (p*q) :=
  fun x m => by rw [Perm.mul_apply,v x m,u x m]

private theorem On.grow (u : On U p) (le : U ⊆ R) : On R p :=
  fun x m => u x (fun a => m (le a))

private theorem onTurn (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) :
    On U (turn a b c) :=
  fun _ m => outside (fun h => m (h ▸ ha)) (fun h => m (h ▸ hb)) (fun h => m (h ▸ hc))

private theorem cross (conn : Joined T U) (s : R ⊆ U) (ne : R.Nonempty)
    (proper : R ≠ U) :
    ∃ a b c, T a b c ∧ a ∈ R ∧ b ∈ U ∧ b ∉ R ∧ c ∈ U := by
  by_contra no
  obtain ⟨x,hx⟩ := ne
  apply proper
  apply Subset.antisymm s
  intro y hy
  exact conn (fun t => t ∈ R)
    (fun a b c e _ hb hc ha => of_not_not fun v => no ⟨a,b,c,e,ha,hb,v,hc⟩) x y (s hx) hy hx

private theorem maxSub (U : Finset (Fin n)) (P : Finset (Fin n) → Prop)
    (seed : ∃ s, s ⊆ U ∧ P s) :
    ∃ s, s ⊆ U ∧ P s ∧ ∀ t, t ⊆ U → P t → t.card ≤ s.card := by
  classical
  obtain ⟨s,m,k⟩ := exists_max_image (U.powerset.filter P) card
    (by simpa [Finset.Nonempty] using seed)
  simp only [mem_filter,mem_powerset] at m k
  exact ⟨s,m.1,m.2,fun t a b => k t ⟨a,b⟩⟩

private def Go (T : System3 n) (U : Finset (Fin n)) (x y : Fin n) (k : ℕ) :=
  ∃ p, Word T p k ∧ On U p ∧ p x = y

private theorem Go.more (g : Go T U x y i) (le : i ≤ j) : Go T U x y j := by
  obtain ⟨p,h,u,e⟩ := g
  exact ⟨p,h.more le,u,e⟩

private theorem Go.next (H : Triangles T) (g : Go T U x a i) (e : T a b c)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : Go T U x b (i+1) := by
  obtain ⟨p,w,m,r⟩ := g
  exact ⟨_,((Word.step e).mul w).more (by omega),(onTurn ha hb hc).mul m,
    by rw [Perm.mul_apply,r,first H e]⟩

private theorem Go.self (T : System3 n) (U : Finset (Fin n)) (x : Fin n) :
    Go T U x x 0 := ⟨1,.one,fun _ _ => rfl,rfl⟩

/-- At the last one-point extension the potential 2|R| - 3k may
decrease by one. Everywhere else it can be kept at least two. -/
private theorem short (H : Triangles T) (C : Joined T U)
    (hx : x ∈ U) (hy : y ∈ U) : Go T U x y (2*U.card/3) := by
  let P := fun R : Finset (Fin n) =>
    ∃ k : ℕ, 3*k+2 ≤ 2*R.card ∧ ∀ t ∈ R, Go T U x t k
  obtain ⟨s,su,⟨k,K,g⟩,maximal⟩ := maxSub U P
    ⟨{x},by simp [hx],0,by simp,by simp [Go.self]⟩
  by_cases full : s = U
  · subst s
    exact (g y hy).more (by omega)
  obtain ⟨a,b,c,e,ha,hb,bn,hc⟩ := cross C su (card_pos.mp (by omega)) full
  have gb := (g a ha).next H e (su ha) hb hc
  have bs : insert b s ⊆ U := insert_subset hb su
  have sz := card_insert_of_notMem bn
  by_cases last : insert b s = U
  · subst last
    rcases mem_insert.mp hy with rfl | ym
    · exact gb.more (by omega)
    · exact (g y ym).more (by omega)
  obtain ⟨d,f,l,r,dm,fm,fn,lm⟩ := cross C bs (insert_nonempty _ _) last
  have big := card_insert_of_notMem fn
  have noShort : ¬Go T U x f (k+1) := by
    intro gf
    have m := maximal _ (insert_subset fm bs)
      ⟨k+1,by omega,by
        simp only [forall_mem_insert]
        exact ⟨gf,gb,fun u w => (g u w).more (by omega)⟩⟩
    omega
  rcases mem_insert.mp dm with de | ds
  · subst d
    by_cases ls : l ∈ s
    · exact (noShort ((g l ls).next H (flip3 H r) lm fm hb)).elim
    have nl : l ∉ insert f (insert b s) := by
      obtain ⟨_,fl,lb,_,_⟩ := H _ _ _ r
      simp [fl.symm,lb,ls]
    have big' := card_insert_of_notMem nl
    have m := maximal _ (insert_subset lm (insert_subset fm bs))
      ⟨k+2,by omega,by
        simp only [forall_mem_insert]
        exact ⟨gb.next H (rev3 H r) hb lm fm,gb.next H r hb fm lm,gb.more (by omega),
          fun u w => (g u w).more (by omega)⟩⟩
    omega
  · exact (noShort ((g d ds).next H r (su ds) fm lm)).elim

private def Ready (T : System3 n) (U : Finset (Fin n)) :=
  U.Nonempty ∧ Joined T U ∧ ∀ g : Perm (Fin n), On U g → sign g = 1 →
    ∃ k, Word T g⁻¹ k ∧ 3*k ≤ U.card^2+4*U.card

private theorem old : U ⊆ insert x (insert y U) := fun _ h => by simp [h]

private theorem inY : y ∈ insert x (insert y U) := by simp

private theorem joinMore (H : Triangles T) (C : Joined T U)
    (e : T a x y) (ha : a ∈ U) : Joined T (insert x (insert y U)) := by
  intro P K i j hi hj m
  have f := C P (fun u v w r l q t => K u v w r (old l) (old q) (old t))
  have g : ∀ t ∈ insert x (insert y U), P t ↔ P a := by
    intro t ht
    have ax : a ∈ insert x (insert y U) := old ha
    simp only [mem_insert] at ht
    rcases ht with rfl | rfl | hm
    · exact ⟨K _ _ _ (cyc H (rev3 H e) |> cyc H) (mem_insert_self _ _) ax inY,K _ _ _ e ax (mem_insert_self _ _) inY⟩
    · exact ⟨K _ _ _ (cyc H (cyc H e)) inY ax (mem_insert_self _ _),K _ _ _ (rev3 H e) ax inY (mem_insert_self _ _)⟩
    · exact ⟨f _ _ hm ha,f _ _ ha hm⟩
  exact (g j hj).mpr ((g i hi).mp m)

private theorem On.drop (u : On (insert x U) p) (e : p x = x) : On U p :=
  fun t tU => if tx : t = x then tx.symm ▸ e else u t (by simp [tx,tU])

/-- Place x by one transport to the anchor and one turn at most. -/
private theorem place (H : Triangles T) (C : Joined T U) (ha : a ∈ U)
    (e : T a x y) (m : z ∈ insert x (insert y U)) :
    Go T (insert x (insert y U)) z x (2*U.card/3+1) := by
  simp only [mem_insert] at m
  rcases m with v | v | m
  · subst z
    exact (Go.self _ _ _).more (Nat.zero_le _)
  · subst z
    exact ⟨_,(Word.step (flip3 H e)).more (by omega),onTurn inY (mem_insert_self _ _) (old ha),first H (flip3 H e)⟩
  · obtain ⟨s,w,o,t⟩ := short H C m ha
    exact Go.next H ⟨s,w,o.grow old,t⟩ e (old ha) (mem_insert_self _ _) inY

/-- If the second item is at the anchor, first move it off the anchor
within the old region. When there is no such move, parity forbids this case. -/
private theorem dodge (H : Triangles T) (C : Joined T U) (ha : a ∈ U)
    (on : On (insert y U) p) (sg : sign p = 1) (ay : a ≠ y) (m : p y ∈ U) :
    ∃ w, Word T w 1 ∧ On U w ∧ w (p y) ∈ U ∧ w (p y) ≠ a := by
  by_cases eq : p y = a
  · by_cases sU : U = {a}
    · subst U
      have r : p a = y := by
        have j := stays on (x := a) (by simp)
        simp only [mem_insert,mem_singleton] at j
        exact j.resolve_right (fun v => ay (p.injective (v.trans eq.symm)))
      have sw : p = swap y a := by
        ext z
        rw [swap_apply_def]
        split_ifs with h h'
        · rw [h,eq]
        · rw [h',r]
        · rw [on z (by simp [h,h'])]
      rw [sw,sign_swap ay.symm] at sg
      exact absurd sg (by decide)
    obtain ⟨b,t,u,r,hb,ht,na,hu⟩ := cross C (singleton_subset_iff.mpr ha)
      (singleton_nonempty _) (Ne.symm sU)
    rw [mem_singleton] at hb
    subst b
    exact ⟨_,.step r,onTurn ha ht hu,by rw [eq,first H r]; exact ht,
      by rw [eq,first H r]; simpa using na⟩
  · exact ⟨1,Word.one.more (by decide),fun _ _ => rfl,m,eq⟩

private theorem third (a x y : Fin n) : turn y x a a = y := by
  simp [turn]

private theorem placeSecond (H : Triangles T) (C : Joined T U) (ha : a ∈ U)
    (e : T a x y) (nx : x ∉ U) (ny : y ∉ U)
    (on : On (insert y U) p) (sg : sign p = 1) :
    ∃ r, Word T r (2*U.card/3+3) ∧ On U (r * p) := by
  rcases mem_insert.mp (stays on (mem_insert_self y U)) with already | m
  · exact ⟨1,Word.one.more (Nat.zero_le _),by rw [one_mul]; exact on.drop already⟩
  have ay := (H a x y e).2.2.1.symm
  obtain ⟨w,W,ow,mw,ne⟩ := dodge H C ha on sg ay m
  obtain ⟨s,S,os,sa⟩ := short H C mw ha
  have ax : a ∈ insert x (insert y U) := old ha
  have gx : w (p y) ≠ x := fun q => nx (q ▸ mw)
  have gy : w (p y) ≠ y := fun q => ny (q ▸ mw)
  have r := flip3 H e
  have rd := (Word.step r).mul (S.mul ((Word.step e).mul W))
  refine ⟨_,rd.more (by omega),?_⟩
  have ub := ((onTurn inY (mem_insert_self _ _) ax).mul
    ((os.grow old).mul ((onTurn ax (mem_insert_self _ _) inY).mul (ow.grow old)))).mul
    (on.grow (subset_insert _ _))
  refine On.drop (x := y) (On.drop ub ?_) ?_
  · simp only [Perm.mul_apply,on x (by simp [nx,(H a x y e).2.1]),
      ow x nx,middle H e,os y ny,first H r]
  · simp only [Perm.mul_apply,outside ne gx gy,sa,third]

private theorem enlarge (H : Triangles T) (B : Ready T U) (ha : a ∈ U)
    (e : T a x y) (nx : x ∉ U) : Ready T (insert x (insert y U)) := by
  obtain ⟨_,C,sort⟩ := B
  refine ⟨insert_nonempty _ _,joinMore H C e ha,?_⟩
  intro g og sg
  obtain ⟨q,Q,oq,t⟩ := place H C ha e (stays og (mem_insert_self _ _))
  have oqg := (oq.mul og).drop (x := x) (by rw [Perm.mul_apply,t])
  have sq : sign (q*g) = 1 := by rw [map_mul,evenWord H Q,sg,mul_one]
  by_cases my : y ∈ U
  · rw [insert_eq_of_mem my] at oqg ⊢
    obtain ⟨k,w,l⟩ := sort _ oqg sq
    refine ⟨_,by simpa using w.mul Q,?_⟩
    rw [card_insert_of_notMem nx]
    nlinarith [Nat.div_mul_le_self (2*U.card) 3]
  · obtain ⟨r,R,s⟩ := placeSecond H C ha e nx my oqg sq
    obtain ⟨k,w,l⟩ := sort _ s (by rw [map_mul,evenWord H R,sq,mul_one])
    refine ⟨_,by simpa using (w.mul R).mul Q,?_⟩
    have xy := (H a x y e).2.1
    rw [card_insert_of_notMem (by simp [xy,nx] : x ∉ insert y U),card_insert_of_notMem my]
    nlinarith [Nat.div_mul_le_self (2*U.card) 3]

private theorem upper (hn : 3 ≤ n) (H : Triangles T) (C : Joined T univ)
    (p : Perm (Fin n)) (sp : sign p = 1) :
    ∃ k, Word T p k ∧ 3*k ≤ n^2+4*n := by
  let z : Fin n := ⟨0,by omega⟩
  have seed : Ready T {z} := by
    refine ⟨singleton_nonempty _,?_,?_⟩
    · intro P _ x y hx hy px
      simp_all
    · intro g o _
      have t : g = 1 := by
        apply Perm.ext
        intro u
        by_cases m : u ∈ ({z} : Finset _)
        · exact (mem_singleton.mp (stays o m)).trans (mem_singleton.mp m).symm
        · exact o u m
      exact ⟨0,by simp [t]; exact .one,Nat.zero_le _⟩
  obtain ⟨s,su,B,mm⟩ := maxSub univ (Ready T) ⟨{z},subset_univ _,seed⟩
  by_cases f : s = univ
  · subst s
    obtain ⟨k,w,l⟩ := B.2.2 p⁻¹ (by simp [On]) (by simp [sp])
    exact ⟨k,by simpa using w,by simpa using l⟩
  obtain ⟨a,x,y,e,ha,_,nx,_⟩ := cross C su B.1 f
  have t := mm _ (subset_univ _) (enlarge H B ha e nx)
  have he := eq_of_subset_of_card_le old t
  exact (nx (he.symm ▸ mem_insert_self x (insert y s))).elim

/- The path of triples. -/

private def Consecutive (a b c : Fin n) :=
  b.val = a.val + 1 ∧ c.val = b.val + 1

private def path3 : System3 n := fun a b c =>
  Consecutive a b c ∨ Consecutive b c a ∨ Consecutive c a b ∨
    Consecutive c b a ∨ Consecutive a c b ∨ Consecutive b a c

private theorem pathTriangles : Triangles (path3 (n := n)) := by
  intro a b c t
  have h : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    unfold path3 Consecutive at t
    omega
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  unfold path3 at *
  grind

private theorem pathJoined (hn : 3 ≤ n) : Joined (path3 (n := n)) univ := by
  intro P K i j _ _ u
  simp at K
  have Z : ∀ k (l : k < n), P ⟨0,by omega⟩ ↔ P ⟨k,l⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => .rfl
    | succ k ih =>
      intro h
      obtain ⟨c,m⟩ : ∃ c, path3 (n := n) ⟨k,by omega⟩ ⟨k+1,h⟩ c := by
        by_cases endpt : k + 2 < n
        · exact ⟨⟨k+2,endpt⟩,.inl ⟨rfl,rfl⟩⟩
        · exact ⟨⟨k-1,by omega⟩,.inr (.inr (.inl ⟨by simp; omega,rfl⟩))⟩
      exact (ih (by omega)).trans ⟨K _ _ c m,K _ _ c (cyc pathTriangles (flip3 pathTriangles m))⟩
  exact (Z j.val j.isLt).mp ((Z i.val i.isLt).mpr u)

private def invBit (g : Perm (Fin n)) (x y : Fin n) : ℕ :=
  if x < y ∧ g y < g x then 1 else 0

private def inversions (g : Perm (Fin n)) := ∑ x, ∑ y, invBit g x y

private theorem single (g : Perm (Fin n)) (m : b.val = a.val + 1) :
    inversions (g * swap a b) ≤ inversions g + 1 := by
  let s := swap a b
  have edge : ∀ x y, invBit (g * s) x y ≤
      invBit g (s x) (s y) + if x = a then (if y = b then 1 else 0) else 0 := by
    intro x y
    by_cases h : x < y ∧ g (s y) < g (s x)
    · have r : s x < s y ∨ x = a ∧ y = b := by
        have := h.1
        simp only [s,swap_apply_def]
        split_ifs <;> omega
      rcases r with r | ⟨rfl,rfl⟩
      · simp [invBit,Perm.mul_apply,h,r]
      · simp [invBit,Perm.mul_apply,h]
    · simp [invBit,Perm.mul_apply,h]
  calc
    inversions (g * s) ≤ ∑ x, ∑ y, (invBit g (s x) (s y) +
        if x = a then (if y = b then 1 else 0) else 0) :=
      sum_le_sum (fun x _ => sum_le_sum (fun y _ => edge x y))
    _ = inversions g + 1 := by
      simp only [sum_add_distrib]
      have r : ∀ x, (∑ y, invBit g (s x) (s y)) = ∑ y, invBit g (s x) y :=
        fun x => Equiv.sum_comp s (invBit g (s x))
      simp_rw [r]
      rw [Equiv.sum_comp s (fun t => ∑ y, invBit g t y)]
      simp [inversions]

private theorem rotate (ab : a ≠ b) (ac : a ≠ c) :
    turn a b c = turn b c a := by
  unfold turn
  rw [swap_mul_eq_mul_swap]
  simp [swap_apply_of_ne_of_ne ab ac,swap_comm a c]

private theorem twoSteps (g : Perm (Fin n)) (e : Consecutive a b c) :
    inversions (g * turn a b c) ≤ inversions g + 2 := by
  rw [turn,← mul_assoc]
  have h := single g e.1
  have j := single (g * swap a b) e.2
  omega

private theorem twoBack (g : Perm (Fin n)) (e : Consecutive c b a) :
    inversions (g * turn a b c) ≤ inversions g + 2 := by
  rw [turn,swap_comm a b,swap_comm b c,← mul_assoc]
  have h := single g e.2
  have j := single (g * swap b a) e.1
  omega

private theorem pathCost (g : Perm (Fin n)) (e : path3 a b c) :
    inversions (g * turn a b c) ≤ inversions g + 2 := by
  obtain ⟨ab,bc,ca,_,_⟩ := pathTriangles a b c e
  have r := rotate ab ca.symm
  have s := rotate bc ab.symm
  rcases e with m | m | m | m | m | m
  · exact twoSteps g m
  · rw [r]; exact twoSteps g m
  · rw [r,s]; exact twoSteps g m
  · exact twoBack g m
  · rw [r]; exact twoBack g m
  · rw [r,s]; exact twoBack g m

private theorem budget (w : Word path3 p k) :
    ∀ q, inversions (q*p) ≤ inversions q + 2*k := by
  induction w with
  | one => simp
  | step e => exact fun q => pathCost q e
  | @mul f g i j _ _ u v =>
    intro q
    rw [← mul_assoc]
    have := v (q*f)
    have := u q
    omega
  | more _ _ u => intro q; have := u q; omega

private theorem reversal :
    2 * inversions (Fin.revPerm (n := n)) = n*(n-1) := by
  let f := invBit (Fin.revPerm (n := n))
  have b : ∀ i j, f i j + f j i + (if i = j then 1 else 0) = 1 := by
    intro i j
    simp only [f,invBit,Fin.revPerm_apply,Fin.rev_lt_rev]
    split_ifs <;> omega
  have h : ∑ i, ∑ j, (f i j + f j i + if i = j then 1 else 0) = n * n := by
    simp only [b]
    simp
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => f j i)] at h
  simp at h
  rw [Nat.mul_sub_one]
  change 2 * ∑ i, ∑ j, f i j = _
  omega

private theorem lower (hn : 3 ≤ n) :
    ∃ p : Perm (Fin n), sign p = 1 ∧
        ∀ k, Word path3 p k → n*(n-1) ≤ 4*k+2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let r := Fin.revPerm (n := n)
  obtain ⟨p,hp,m⟩ : ∃ p : Perm (Fin n), sign p = 1 ∧ inversions r ≤ inversions p + 1 := by
    rcases Int.units_eq_one_or (sign r) with h | h
    · exact ⟨r,h,by omega⟩
    · have ab : a ≠ b := by simp [a,b]
      have u := single (r * swap a b) (a := a) (b := b) rfl
      rw [mul_assoc,swap_mul_self,mul_one] at u
      exact ⟨r * swap a b,by simp [sign_swap ab,h],u⟩
  refine ⟨p,hp,fun k w => ?_⟩
  have t := budget w 1
  have zz : inversions (1 : Perm (Fin n)) = 0 :=
    sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => if_neg fun h => lt_asymm h.1 h.2
  rw [one_mul,zz] at t
  have v : 2 * inversions r = n*(n-1) := reversal
  omega

end OMA.S_mse_3775949

open OMA.S_mse_3775949 in
theorem OMA.solution : type_of% @OMA.S_mse_3775949.main := by
  intro n hn
  exact ⟨fun _ h c => upper hn h c,path3,pathTriangles,pathJoined hn,lower hn⟩
