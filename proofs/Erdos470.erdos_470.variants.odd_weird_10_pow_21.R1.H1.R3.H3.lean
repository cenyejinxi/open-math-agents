import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3

/-!
Pseudoperfectness for odd primitive abundant multiples of 105 below 10^21
that are not multiples of 9. See Wenjie Fang (2022), arXiv:2207.12906
for the known odd weird number bound. This formalization proves the specified
case by constructing a subset of proper divisors with sum equal to the excess.
The complement then has sum n.

We propagate intervals of subset sums along layers of divisors, using
abundance bounds to control gaps. The exceptional 1155 branch uses two
further prime factors to seed its interval. Small excesses require separate
arithmetic certificates, including a search for excess 2 or 14 when 525
divides n. Every enumeration is certified in the kernel.
-/

open Finset
namespace Dense105
abbrev weight (S : Finset ℕ) := ∑ x ∈ S, x
def Reach (S : Finset ℕ) (L : ℕ) : Prop :=
  ∀ t : ℕ, L ≤ t → t + L ≤ weight S → ∃ T ⊆ S, weight T = t
def Gap (D : Finset ℕ) : Prop := ∀ S : Finset ℕ, ¬ D ⊆ S →
  ∃ x ∈ D, x ∉ S ∧ x ≤ weight S + 2
structure Ready (A : ℕ) (L : ℕ) : Prop where
  reach : Reach A.properDivisors L
  gap : Gap A.properDivisors
end Dense105
namespace Dense105
def Afford : Prop := ∀ n A r : ℕ, n < 10^21 → Odd n → 105 ∣ n → ¬ 9 ∣ n →
    n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    525 ≤ A → 105 ∣ A → A ≠ 1155 → A*r = n → 1 < r →
    (2*r.minFac + 245 ≤ weight A.divisors ∧ r.minFac + 245 ≤ weight A.properDivisors ∧
      (2*r.minFac + 245 ≤ weight A.properDivisors ∨
       A + 245 ≤ weight A.properDivisors + r.minFac ∨ A = 525)) ∨
      (r.Prime ∧ weight n.properDivisors - n + 123 ≤ weight A.properDivisors)
def Special : Prop := ∀ v : ℕ, 1 < v → 1144 < v.minFac → 1155*v < 10^21 →
    Odd (1155*v) → ¬ 9 ∣ (1155*v) → (1155*v).Abundant →
    (∀ d ∈ (1155*v).properDivisors, d.Deficient) →
    123 ≤ weight (1155*v).properDivisors - 1155*v → (1155*v).Pseudoperfect
end Dense105
namespace Dense105
def Cases (n : ℕ) : Prop :=
  (525 ∣ n) ∨
  (∃ q : ℕ, q.Prime ∧ 11 ≤ q ∧ q ≤ 127 ∧ 735*q ∣ n ∧ ¬525 ∣ n) ∨
  (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ≤ 67 ∧ 105*p ∣ n ∧ ¬525 ∣ n ∧ ¬735 ∣ n) ∨
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 71 ≤ p ∧ p ≤ 89 ∧ p < q ∧ q ≤ 107 ∧
    105*p*q ∣ n ∧ ¬525 ∣ n ∧ ¬735 ∣ n)
end Dense105

open Finset
namespace Dense105

private def coinFlags : List ℕ → ℕ
  | [] => 1
  | d :: l => let w := coinFlags l; w ||| (w <<< d)

private def noJump : List ℕ → Bool
  | [] => true
  | d :: l => decide (d ≤ l.sum + 2) && noJump l

private lemma coinWeight {l : List ℕ} (hd : l.Nodup) :
    weight l.toFinset = l.sum := by
  rw [weight, List.sum_toFinset (fun x => x) hd]
  simp

private lemma gapCheck {l : List ℕ} (hd : l.Nodup) (h : noJump l = true) :
    Gap l.toFinset := by
  induction l with
  | nil => exact fun _ h => (h (empty_subset _)).elim
  | cons d l ih =>
    simp only [noJump, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hd
    rw [List.toFinset_cons]
    intro S hs
    by_cases sub : l.toFinset ⊆ S
    · have le := Finset.sum_le_sum_of_subset (f := fun x => x) sub
      change weight l.toFinset ≤ weight S at le
      rw [coinWeight hd.2] at le
      exact ⟨d,mem_insert_self _ _,fun e => hs (insert_subset e sub),by omega⟩
    · obtain ⟨x,hx,out,le⟩ := ih hd.2 h.2 S sub
      exact ⟨x,mem_insert_of_mem hx,out,le⟩

private lemma coinsHit {l : List ℕ} {E : ℕ} (hd : l.Nodup)
    (h : (coinFlags l).testBit E = true) :
    ∃ T ⊆ l.toFinset, weight T = E := by
  induction l generalizing E with
  | nil =>
    cases E with
    | zero => exact ⟨∅,empty_subset _,by simp [weight]⟩
    | succ E => simp [coinFlags, Nat.testBit_succ] at h
  | cons d l ih =>
    rw [List.nodup_cons] at hd
    simp only [coinFlags, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨he,h⟩
    · obtain ⟨s,hs,hx⟩ := ih hd.2 h
      exact ⟨s,hs.trans (subset_insert _ _),hx⟩
    · obtain ⟨s,hs,eq⟩ := ih hd.2 h
      have ne : d ∉ s := fun hds => hd.1 (List.mem_toFinset.mp (hs hds))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [weight, sum_insert ne]
      unfold weight at eq
      omega

def windowBits (l : List ℕ) (L : ℕ) := (2 ^ (l.sum + 1 - 2*L) - 1 : ℕ) <<< L
def seedChecks (l : List ℕ) (L : ℕ) : Bool :=
  decide l.Nodup && noJump (l.insertionSort (· ≥ ·)) && (coinFlags l &&& windowBits l L == windowBits l L)

theorem checkedReady {l : List ℕ} {a L : ℕ} (eq : a.properDivisors = l.toFinset)
    (h : seedChecks l L = true) : Ready a L := by
  simp only [seedChecks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  constructor
  · rw [eq]
    intro t lo hi
    rw [coinWeight h.1.1] at hi
    have bit : (windowBits l L).testBit t = true := by
      rw [windowBits,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true]
      exact ⟨decide_eq_true lo,decide_eq_true (by omega)⟩
    have bits := congrArg (fun z : ℕ => z.testBit t) h.2
    rw [Nat.testBit_and,bit,Bool.and_true] at bits
    exact coinsHit h.1.1 bits
  · rw [eq]
    have perm := List.perm_insertionSort (· ≥ ·) l
    have same : (l.insertionSort (· ≥ ·)).toFinset = l.toFinset := by
      ext x
      rw [List.mem_toFinset,List.mem_toFinset,perm.mem_iff]
    rw [← same]
    exact gapCheck (perm.nodup_iff.mpr h.1.1) h.1.2

theorem checkedSmall {l : List ℕ} {a L E : ℕ} (eq : a.properDivisors = l.toFinset)
    (h : seedChecks l L = true) (b : (coinFlags l).testBit E = true) :
    ∃ T ⊆ a.properDivisors, weight T = E := by
  rw [eq]
  simp only [seedChecks,Bool.and_eq_true,decide_eq_true_eq] at h
  exact coinsHit h.1.1 b

theorem mulCoinEq {a p : ℕ} {l : List ℕ} (h : a.properDivisors = l.toFinset)
    (ha : 0 < a) (hp : p.Prime) :
    (a*p).properDivisors = (a :: l.map (·*p) ++ l).toFinset := by
  ext x
  have ha' := hp.one_lt
  have hlt : a < a*p := by nlinarith
  have hl (d : ℕ) : d ∈ l ↔ d ∣ a ∧ d < a := by
    rw [← List.mem_toFinset,h.symm, Nat.mem_properDivisors]
  simp only [Nat.mem_properDivisors,List.mem_toFinset,List.mem_append,List.mem_cons,List.mem_map,hl]
  constructor
  · rintro ⟨dv,lt⟩
    by_cases hxp : p ∣ x
    · obtain ⟨d,rfl⟩ := hxp
      rw [Nat.mul_comm p] at dv lt ⊢
      exact Or.inl (Or.inr ⟨d, ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos dv,
        (Nat.mul_lt_mul_right hp.pos).mp lt⟩, rfl⟩)
    · have dx := (hp.coprime_iff_not_dvd.mpr hxp).symm.dvd_of_dvd_mul_right dv
      rcases (Nat.le_of_dvd ha dx).eq_or_lt with rfl|lt'
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨dx,lt'⟩
  · rintro ((rfl|⟨d,⟨hd,lt⟩,rfl⟩)|⟨dx,lt⟩)
    · exact ⟨dvd_mul_right _ _,hlt⟩
    · exact ⟨Nat.mul_dvd_mul hd dvd_rfl,(Nat.mul_lt_mul_right hp.pos).mpr lt⟩
    · exact ⟨dvd_mul_of_dvd_left dx _,lt.trans hlt⟩
end Dense105
namespace Dense105
def d105 : List ℕ := [35,21,15,7,5,3,1]
def coins1 (p : ℕ) : List ℕ :=
  if p = 5 then [175,105,75,35,25,21,15,7,5,3,1]
  else if p = 7 then [245,147,105,49,35,21,15,7,5,3,1]
  else 105 :: d105.map (·*p) ++ d105

def coins2 (p q : ℕ) : List ℕ :=
  105*p :: (coins1 p).map (·*q) ++ coins1 p

private theorem divisor1 {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) :
    (105*p).properDivisors = (coins1 p).toFinset := by
  by_cases h5 : p = 5
  · subst p
    decide +kernel
  by_cases h7 : p = 7
  · subst p
    decide +kernel
  have h105 : (105 : ℕ).properDivisors = d105.toFinset := by decide +kernel
  rw [coins1, if_neg h5, if_neg h7]
  exact mulCoinEq h105 (by decide) hp

private theorem divisor2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 71 ≤ p) :
    (105*p*q).properDivisors = (coins2 p q).toFinset :=
  mulCoinEq (divisor1 hp (by omega)) (by omega) hq

private def onePrimes : List ℕ := (List.range' 5 63).filter (fun p => decide p.Prime)
private def twoPrimes : List ℕ := (List.range' 71 19).filter (fun p => decide p.Prime)
private def nextPrimes (p : ℕ) : List ℕ :=
  (List.range' 73 35).filter (fun q => decide (q.Prime ∧ p < q))
private def lowTargets : List ℕ := (List.range 10).map fun i => 12*i+6

private def chkOne (p : ℕ) : Bool :=
  seedChecks (coins1 p) 123 && lowTargets.all (coinFlags (coins1 p)).testBit
private def chkTwo (p q : ℕ) : Bool :=
  seedChecks (coins2 p q) 123 && lowTargets.all
    (fun E => decide (p = 73 ∧ 97 ≤ q ∧ E = 90) || (coinFlags (coins2 p q)).testBit E)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private theorem oneOk : onePrimes.all chkOne = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem twoOk : twoPrimes.all (fun p => (nextPrimes p).all (chkTwo p)) = true := by
  decide +kernel

private theorem candOne {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p ≤ 67) :
    chkOne p = true := by
  apply List.all_eq_true.mp oneOk
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-5,by omega,by omega⟩,decide_eq_true hp⟩

private theorem candTwo {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 71 ≤ p)
    (hi : p ≤ 89) (lt : p < q) (top : q ≤ 107) : chkTwo p q = true := by
  have pu : p ∈ twoPrimes :=
    List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-71,by omega,by omega⟩,decide_eq_true hp⟩
  have ll : 73 ≤ q := by
    by_contra! h
    have : q = 72 := by omega
    subst q
    exact (by decide : ¬ Nat.Prime 72) hq
  apply List.all_eq_true.mp (List.all_eq_true.mp twoOk p pu)
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨q-73,by omega,by omega⟩,decide_eq_true ⟨hq,lt⟩⟩

end Dense105
namespace Dense105

theorem ready_one {p : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p ≤ 67) : Ready (105*p) 123 :=
  checkedReady (divisor1 hp lo) (Bool.and_eq_true_iff.mp (candOne hp lo hi)).1

theorem ready_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 71 ≤ p) (hi : p ≤ 89)
    (lt : p < q) (top : q ≤ 107) : Ready (105*p*q) 123 :=
  checkedReady (divisor2 hp hq lo) (Bool.and_eq_true_iff.mp (candTwo hp hq lo hi lt top)).1

theorem ready_1155 : Ready 1155 3 :=
  checkedReady (divisor1 (p := 11) (by decide) (by decide)) (by decide +kernel)

theorem readyFive : Ready 525 18 :=
  checkedReady (divisor1 (p := 5) (by decide) (by decide)) (by decide +kernel)

theorem small_525 {E : ℕ} (_rem : E % 4 = 2) (he : 18 ≤ E) (hi : E ≤ 122) :
    ∃ T ⊆ (525 : ℕ).properDivisors, weight T = E := by
  have wt : weight (525 : ℕ).properDivisors = 467 := by decide +kernel
  exact readyFive.reach E he (by omega)

private theorem lowMem {E : ℕ} (rem : E % 12 = 6) (he : E ≤ 122) :
    E ∈ lowTargets := List.mem_map.mpr ⟨E/12,List.mem_range.mpr (by omega),by omega⟩

theorem small_one {p E : ℕ} (hp : p.Prime) (lo : 5 ≤ p) (hi : p ≤ 67)
    (rem : E % 12 = 6) (he : E ≤ 122) : ∃ T ⊆ (105*p).properDivisors, weight T = E := by
  have ok := candOne hp lo hi
  rw [chkOne,Bool.and_eq_true] at ok
  exact checkedSmall (divisor1 hp lo) ok.1 (List.all_eq_true.mp ok.2 E (lowMem rem he))

theorem small_two {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 71 ≤ p) (hi : p ≤ 89)
    (lt : p < q) (top : q ≤ 107) (rem : E % 12 = 6) (he : E ≤ 122)
    (except : p = 73 → 97 ≤ q → E ≠ 90) :
    ∃ T ⊆ (105*p*q).properDivisors, weight T = E := by
  have ok := candTwo hp hq lo hi lt top
  rw [chkTwo,Bool.and_eq_true] at ok
  apply checkedSmall (divisor2 hp hq lo) ok.1
  have x := List.all_eq_true.mp ok.2 E (lowMem rem he)
  rw [Bool.or_eq_true, decide_eq_true_eq] at x
  exact x.resolve_left (fun z => except z.1 z.2.1 z.2.2)

end Dense105

open Finset
namespace Dense105.Layers
abbrev full (a : ℕ) := weight a.divisors
abbrev part (a : ℕ) := weight a.properDivisors
lemma eqn (a : ℕ) : full a = part a + a :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self
lemma nested {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  obtain ⟨hda, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hda.trans h, hlt.trans_le (Nat.le_of_dvd hb h)⟩

lemma monoSum {S T : Finset ℕ} (h : S ⊆ T) : weight S ≤ weight T := sum_le_sum_of_subset h

lemma scaled {c : ℕ} {S T : Finset ℕ} (cp : 0 < c)
    (hs : ∀ d ∈ T, c*d ∈ S) (a : Finset ℕ) (ha : a ⊆ S)
    (dis : ∀ d ∈ T, c*d ∉ a) :
    weight a + c * weight T ≤ weight S := by
  have union : a ∪ (T.image (c * ·)) ⊆ S := union_subset ha (by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact hs d hd)
  have adj : Disjoint a (T.image (c * ·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    exact dis d hd hx
  have h := monoSum union
  unfold weight at *
  rw [sum_union adj, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left cp he)] at h
  rwa [mul_sum]


lemma ReachInsert {S : Finset ℕ} {L x : ℕ} (h : Reach S L) (xn : x ∉ S)
    (hbl : x + (2*L-1) ≤ weight S) : Reach (insert x S) L := by
  intro t lt top
  have eq : weight (insert x S) = x + weight S := sum_insert xn
  by_cases suff : t + L ≤ weight S
  · obtain ⟨R,rs,hr⟩ := h t lt suff
    exact ⟨R,rs.trans (subset_insert _ _),hr⟩
  obtain ⟨R,rs,hr⟩ := h (t-x) (by omega) (by omega)
  have n : x ∉ R := fun hx => xn (rs hx)
  refine ⟨insert x R,insert_subset_insert x rs,?_⟩
  have e : weight (insert x R) = x + weight R := sum_insert n
  omega

def Grows (A B L : ℕ) : Prop := A.properDivisors ⊆ B.properDivisors ∧
  ∀ S : Finset ℕ, A.properDivisors ⊆ S → ¬ B.properDivisors ⊆ S →
  ∃ x ∈ B.properDivisors, x ∉ S ∧ x + (2*L-1) ≤ weight S

lemma Grows.apply {A B L : ℕ} (h : Grows A B L) (r : Ready A L) : Ready B L := by
  classical
  refine ⟨?_, ?_⟩
  · let U := B.properDivisors.powerset.filter (fun S => A.properDivisors ⊆ S ∧ Reach S L)
    have hu : U.Nonempty :=
      ⟨A.properDivisors,mem_filter.mpr ⟨mem_powerset.mpr h.1,Subset.refl _,r.reach⟩⟩
    obtain ⟨S,hS,best⟩ := exists_max_image U card hu
    obtain ⟨ss,inc,ds⟩ := mem_filter.mp hS
    have sub := mem_powerset.mp ss
    by_cases all : B.properDivisors ⊆ S
    · exact (Subset.antisymm sub all) ▸ ds
    obtain ⟨x,hx,xn,bound⟩ := h.2 S inc all
    have ex : insert x S ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,sub⟩),
        Subset.trans inc (subset_insert _ _),ReachInsert ds xn bound⟩
    have big := best _ ex
    rw [card_insert_of_notMem xn] at big
    omega
  intro S hn
  by_cases t : A.properDivisors ⊆ S
  · obtain ⟨x,hx,nx,l⟩ := h.2 _ t hn
    exact ⟨x,hx,nx,by omega⟩
  obtain ⟨x,hx,nx,l⟩ := r.gap _ t
  exact ⟨x,h.1 hx,nx,l⟩

def Extends (b A c L : ℕ) : Prop :=
  ∀ T : Finset ℕ, ¬ b.properDivisors ⊆ T →
    ∃ d ∈ b.properDivisors, d ∉ T ∧
      (c*d + (2*L-1) ≤ part A + c * weight T ∨
      (A + (2*L-1) ≤ part A + c * weight T ∧ c*d + (2*L-1) ≤ part A + A + c * weight T))

lemma layer {b q k L : ℕ} (hb : 1 < b) (hq : q.Prime) (hc : q.Coprime b)
    (bl : b ≤ 2 * part b) (lower : (2*L-1) ≤ part (b*q^k))
    (h : Extends b (b*q^k) (q^(k+1)) L) (g : Ready (b*q^k) L) :
    Ready (b*q^(k+1)) L := by
  apply Grows.apply (A := (b*q^k)) _ g
  let A := b*q^k
  let c := q^(k+1)
  have q0 := hq.pos
  have A0 : 0 < A := by unfold A; positivity
  have c0 : 0 < c := by unfold c; positivity
  have mul : b*q^(k+1) = A*q := by rw [pow_succ, ← mul_assoc]
  have old : A ∈ (b*q^(k+1)).properDivisors :=
    Nat.mem_properDivisors.mpr (mul.symm ▸
      ⟨dvd_mul_right _ _, by nlinarith [hq.one_lt]⟩ : A ∣ b*q^(k+1) ∧ A < b*q^(k+1))
  refine ⟨nested (Nat.mem_properDivisors.mp old).1 (by positivity), ?_⟩
  intro S hs hn
  change A.properDivisors ⊆ S at hs
  have new (d : ℕ) (hd : d ∈ b.properDivisors) : c*d ∈ (b*q^(k+1)).properDivisors := by
    obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm b]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ h1, Nat.mul_lt_mul_of_pos_left h2 c0⟩
  have notdvd (d : ℕ) : ¬ c*d ∣ A := by
    intro h
    have t : q^k*q ∣ q^k*b := by
      rw [← pow_succ,mul_comm _ b]
      exact (dvd_mul_right c d).trans h
    exact hq.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mul_dvd_mul_left (by positivity) t)
  let T := b.properDivisors.filter (fun d => c*d ∈ S)
  have sel (d : ℕ) (hd : d ∈ T) : c*d ∈ S := (mem_filter.mp hd).2
  have dis (d : ℕ) (_ : d ∈ T) : c*d ∉ A.properDivisors :=
    fun hd => notdvd d (Nat.mem_properDivisors.mp hd).1
  have basic : part A + c*weight T ≤ weight S := scaled c0 sel _ hs dis
  by_cases aa : A ∉ S ∧ A+(2*L-1) ≤ weight S
  · exact ⟨A,old,aa⟩
  change (2*L-1) ≤ part A at lower
  have missing : ¬ b.properDivisors ⊆ T := by
    intro cover
    have A_in : A ∈ S := by
      by_contra no
      have h : part b ≤ weight T := monoSum cover
      have b2 : b ≤ 2 * weight T := by omega
      have m2 : A ≤ c*weight T := by
        have u := Nat.mul_le_mul_left (q^k) b2
        have w := Nat.mul_le_mul_right (q^k * weight T) hq.two_le
        unfold c A
        rw [pow_succ',mul_comm b]
        nlinarith
      exact aa ⟨no,by omega⟩
    apply hn
    intro x hx
    obtain ⟨⟨z,e⟩,lt⟩ := Nat.mem_properDivisors.mp hx
    by_cases dv : q ∣ z
    · obtain ⟨w,rfl⟩ := dv
      rw [mul,mul_comm q w,← mul_assoc] at e
      have ez := Nat.eq_of_mul_eq_mul_right hq.pos e
      have xd : x ∣ A := ⟨w,ez⟩
      rcases (Nat.le_of_dvd A0 xd).eq_or_lt with eq|le
      · rwa [eq]
      exact hs (Nat.mem_properDivisors.mpr ⟨xd,le⟩)
    have hz : z ∣ b := (hq.coprime_iff_not_dvd.mpr dv).symm.pow_right (k+1)
      |>.dvd_of_dvd_mul_right (show z ∣ b*q^(k+1) from ⟨x,e.trans (mul_comm x z)⟩)
    obtain ⟨d,ed⟩ := hz
    have zp : 0 < z := Nat.pos_of_dvd_of_pos (show z ∣ b from ⟨d,ed⟩) (by omega)
    have xd : x = c*d := by
      apply Nat.eq_of_mul_eq_mul_right zp
      rw [← e,ed]
      unfold c
      ring
    rw [xd] at lt ⊢
    rw [mul_comm b] at lt
    exact sel d (cover (Nat.mem_properDivisors.mpr
      ⟨⟨z,ed.trans (mul_comm z d)⟩,Nat.lt_of_mul_lt_mul_left lt⟩))
  obtain ⟨d,hd,dm,le⟩ := h _ missing
  refine ⟨c*d,new d hd,fun hx => dm (mem_filter.mpr ⟨hd,hx⟩),?_⟩
  rcases le with l|⟨f,l⟩
  · exact l.trans basic
  have x : A ∈ S := Classical.byContradiction fun n => aa ⟨n,f.trans basic⟩
  have add : insert A A.properDivisors ⊆ S := insert_subset_iff.mpr ⟨x,hs⟩
  have disc (d : ℕ) (h : d ∈ T) : c*d ∉ insert A A.properDivisors := by
    intro h'
    rcases mem_insert.mp h' with he|he
    · exact notdvd d (dvd_of_eq he)
    exact dis d h he
  have h := scaled c0 sel _ add disc
  have miss : A ∉ A.properDivisors := fun ha => (Nat.mem_properDivisors.mp ha).2.false
  have eq : weight (insert A A.properDivisors) = A+part A := sum_insert miss
  rw [eq] at h
  exact l.trans (by rw [add_comm (part A) A];exact h)
end Dense105.Layers

open Finset
namespace Dense105.Layers

def Jump (D : Finset ℕ) (g : ℕ) : Prop := ∀ T : Finset ℕ, ¬ D ⊆ T →
  ∃ d ∈ D, d ∉ T ∧ d ≤ weight T + g

lemma scalePart {A : ℕ} (m : ℕ) (m0 : 0 < m) : part A * m ≤ part (A*m) := by
  have h := scaled m0 (T:=A.properDivisors) (S:=(A*m).properDivisors)
    (fun d hd => by
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
      rw [mul_comm _ d]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv m,Nat.mul_lt_mul_of_pos_right lt m0⟩)
      ∅ (empty_subset _) (by simp)
  rw [mul_comm]
  exact le_trans (Nat.le_add_left _ _) h

lemma capacity {b q L k x g : ℕ} (hq : q.Prime) (hc : q.Coprime b)
    (hb : 1 < b) (bl : b ≤ 2*part b)
    (hx : x ∈ b.properDivisors) (jump : Jump b.properDivisors g)
    (low : q^(k+1)*x + (2*L-1) ≤ part (b*q^k))
    (high : q^(k+1)*g + (2*L-1) ≤ part (b*q^k) ∨
      (b*q^k + (2*L-1) ≤ part (b*q^k) + q^(k+1)*x ∧
       q^(k+1)*g + (2*L-1) ≤ part (b*q^k) + b*q^k))
    (h : Ready (b*q^k) L) (j : ℕ) : Ready (b*q^(k+j)) L := by
  have qp := hq.pos
  induction j with
  | zero => exact h
  | succ j ih =>
    have p0 : 1 ≤ q^j := Nat.one_le_pow _ _ qp
    have bound : part (b*q^k)*q^j ≤ part (b*q^(k+j)) := by
      rw [pow_add,← mul_assoc]
      exact scalePart _ p0
    have scale (a d : ℕ) (le : a+(2*L-1) ≤ part (b*q^k) + d) :
        a*q^j+(2*L-1) ≤ part (b*q^(k+j)) + d*q^j := by
      have m := Nat.mul_le_mul_right (q^j) le
      rw [add_mul,add_mul] at m
      have g := Nat.le_mul_of_pos_right (2*L-1) p0
      omega
    have e (t : ℕ) : q^(k+1)*t*q^j = q^(k+j+1)*t := by
      rw [mul_right_comm,← pow_add,add_right_comm]
    have mn := scale _ 0 (by simpa using low : q^(k+1)*x+(2*L-1) ≤ part (b*q^k)+0)
    rw [e,zero_mul,add_zero] at mn
    refine layer (k:=k+j) hb hq hc bl (by omega) ?_ ih
    intro T miss
    by_cases xm : x ∈ T
    · obtain ⟨d,hd,dm,dl⟩ := jump T miss
      refine ⟨d,hd,dm,?_⟩
      have le := Nat.mul_le_mul_left (q^(k+j+1)) dl
      rw [mul_add] at le
      rcases high with hi|⟨h1,h2⟩
      · have t := scale _ 0 (by simpa using hi : q^(k+1)*g+(2*L-1) ≤ part (b*q^k)+0)
        rw [e,zero_mul,add_zero] at t
        exact .inl (by omega)
      have t := scale _ _ h1
      have u := scale _ _ h2
      have v : x ≤ weight T := by simpa [weight] using monoSum (singleton_subset_iff.mpr xm)
      have w := Nat.mul_le_mul_left (q^(k+j+1)) v
      rw [e,mul_assoc b,← pow_add] at t u
      exact .inr ⟨by omega,by omega⟩
    exact ⟨x,hx,xm,.inl (by omega)⟩

lemma start {b q L : ℕ} (hq : q.Prime) (hc : q.Coprime b)
    (hb : 1 < b) (bl : b ≤ 2*part b) (h : Ready b L)
    (low : q+(2*L-1) ≤ part b)
    (big : 2*q+(2*L-1) ≤ full b)
    (hi : 2*q+(2*L-1) ≤ part b ∨ b+(2*L-1) ≤ part b + q)
    (j : ℕ) : Ready (b*q^j) L := by
  rw [eqn] at big
  have t := capacity (k:=0) (L:=L) (x:=1) (g:=2) hq hc hb bl
    (Nat.mem_properDivisors.mpr ⟨one_dvd _,hb⟩) h.gap
    (by simpa using low) (by simp only [pow_zero,pow_one,mul_one,zero_add];omega) (by simpa using h) j
  simpa using t

end Dense105.Layers

open Finset
namespace Dense105.Layers

lemma scaleGap {D S : Finset ℕ} {x g : ℕ} (x0 : 0 < x)
    (hg : Jump D g) (notall : ¬ ∀ d ∈ D, x*d ∈ S) :
    ∃ d ∈ D, x*d ∉ S ∧ x*d ≤ weight S + g*x := by
  let T := D.filter (fun d => x*d ∈ S)
  have missing : ¬ D ⊆ T := fun all => notall (fun _ hd => (mem_filter.mp (all hd)).2)
  obtain ⟨d,hd,dm,le⟩ := hg _ missing
  have b := scaled (T:=T) x0 (S:=S) (fun _ he => (mem_filter.mp he).2)
    ∅ (empty_subset _) (by simp)
  have ob := Nat.mul_le_mul_left x le
  rw [mul_add,mul_comm x g] at ob
  exact ⟨d,hd,fun he => dm (mem_filter.mpr ⟨hd,he⟩),by omega⟩

private def boolJ (g : ℕ) : List ℕ → Bool
  | [] => true
  | d :: l => decide (d ≤ l.sum + g) && boolJ g l

private lemma sumJ {l : List ℕ} (hd : l.Nodup) :
    weight l.toFinset = l.sum := by
  rw [weight, List.sum_toFinset (fun x => x) hd]
  simp

private lemma jumpCheck {g : ℕ} {l : List ℕ} (hd : l.Nodup) (h : boolJ g l = true) :
    Jump l.toFinset g := by
  induction l with
  | nil => exact fun _ h => (h (empty_subset _)).elim
  | cons d l ih =>
    simp only [boolJ, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons] at hd
    rw [List.toFinset_cons]
    intro S hs
    by_cases sub : l.toFinset ⊆ S
    · have le := Finset.sum_le_sum_of_subset (f := fun x => x) sub
      change weight l.toFinset ≤ weight S at le
      rw [sumJ hd.2] at le
      exact ⟨d,mem_insert_self _ _,fun e => hs (insert_subset e sub),by omega⟩
    · obtain ⟨x,hx,out,le⟩ := ih hd.2 h.2 S sub
      exact ⟨x,mem_insert_of_mem hx,out,le⟩

lemma j21p : Jump (21 : ℕ).properDivisors 3 := by
  rw [show (21 : ℕ).properDivisors = ([7, 3, 1] : List ℕ).toFinset by decide +kernel]
  exact jumpCheck (by decide) (by decide)

lemma j105p : Jump (105 : ℕ).properDivisors 2 := by
  rw [show (105 : ℕ).properDivisors = ([35, 21, 15, 7, 5, 3, 1] : List ℕ).toFinset by decide +kernel]
  exact jumpCheck (by decide) (by decide)

lemma j105d : Jump (105 : ℕ).divisors 18 := by
  rw [show (105 : ℕ).divisors = ([105, 35, 21, 15, 7, 5, 3, 1] : List ℕ).toFinset by decide +kernel]
  exact jumpCheck (by decide) (by decide)

lemma j15p : Jump (15 : ℕ).properDivisors 2 := by
  rw [show (15 : ℕ).properDivisors = ([5, 3, 1] : List ℕ).toFinset by decide +kernel]
  exact jumpCheck (by decide) (by decide)

lemma j15d : Jump (15 : ℕ).divisors 6 := by
  rw [show (15 : ℕ).divisors = ([15, 5, 3, 1] : List ℕ).toFinset by decide +kernel]
  exact jumpCheck (by decide) (by decide)

lemma j75p : Jump (75 : ℕ).properDivisors 6 := by
  rw [show (75 : ℕ).properDivisors = ([25, 15, 5, 3, 1] : List ℕ).toFinset by decide +kernel]
  exact jumpCheck (by decide) (by decide)

lemma j75d : Jump (75 : ℕ).divisors 26 := by
  rw [show (75 : ℕ).divisors = ([75, 25, 15, 5, 3, 1] : List ℕ).toFinset by decide +kernel]
  exact jumpCheck (by decide) (by decide)

lemma jPowers {b p j h l g w : ℕ} (hb : 0 < b) (pp : p.Prime)
    (low : Jump b.divisors l) (high : Jump b.properDivisors h)
    (lg : l ≤ g) (hg : h*p ≤ g+w) (wle : w ≤ full b)
    (cop : w = 0 ∨ p.Coprime b) :
    Jump (b*p^(j+1)).properDivisors (g*p^j) := by
  intro T miss
  have p0 := pp.pos
  by_cases cover : (b*p^j).divisors ⊆ T
  · let R := b.properDivisors.filter (fun d => p^(j+1)*d ∈ T)
    have no : ¬ b.properDivisors ⊆ R := by
      intro ok
      apply miss
      intro x hx
      obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
      obtain ⟨a,u,ad,ud,rfl⟩ := Nat.dvd_mul.mp dv
      obtain ⟨e,ej,rfl⟩ := (Nat.dvd_prime_pow pp).mp ud
      rcases ej.eq_or_lt with eq|le
      · rw [eq] at lt ⊢
        rw [mul_comm]
        exact (mem_filter.mp (ok (Nat.mem_properDivisors.mpr
          ⟨ad,Nat.lt_of_mul_lt_mul_right lt⟩))).2
      exact cover (Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul ad (pow_dvd_pow p (by omega)),by positivity⟩)
    have sz : w*p^j + p^(j+1)*weight R ≤ weight T := by
      rcases cop with rfl|cp
      · have s := scaled (T:=R) (by positivity : 0 < p^(j+1)) (S:=T)
          (fun _ hx => (mem_filter.mp hx).2) ∅ (empty_subset _) (by simp)
        simpa [weight] using s
      have dis (d : ℕ) (_ : d ∈ R) : p^(j+1)*d ∉ (b*p^j).divisors := by
        intro hx
        have f := (dvd_mul_right (p^(j+1)) d).trans (Nat.mem_divisors.mp hx).1
        rw [pow_succ,mul_comm b] at f
        exact pp.coprime_iff_not_dvd.mp cp (Nat.dvd_of_mul_dvd_mul_left (by positivity) f)
      have s := scaled (T:=R) (by positivity : 0 < p^(j+1))
        (fun _ hx => (mem_filter.mp hx).2) _ cover dis
      change full (b*p^j) + _ ≤ _ at s
      have mul : full (b*p^j) = full b * full (p^j) := (cp.pow_left j).symm.sum_divisors_mul
      rw [mul] at s
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul wle (by rw [eqn];omega)) _) s
    obtain ⟨d,hd,dm,dl⟩ := high _ no
    refine ⟨p^(j+1)*d,?_,fun he => dm (mem_filter.mpr ⟨hd,he⟩),?_⟩
    · obtain ⟨ad,lt⟩ := Nat.mem_properDivisors.mp hd
      rw [mul_comm _ d]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right ad _,
        Nat.mul_lt_mul_of_pos_right lt (by positivity : 0 < p^(j+1))⟩
    have le := Nat.mul_le_mul_left (p^(j+1)) dl
    have m := Nat.mul_le_mul_right (p^j) hg
    rw [mul_add,mul_comm _ h,pow_succ',← mul_assoc h] at le
    rw [add_mul] at m
    rw [pow_succ'] at sz ⊢
    omega
  obtain ⟨d,hd,dn⟩ := not_subset.mp cover
  obtain ⟨a,u,ad,ud,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
  obtain ⟨e,ej,rfl⟩ := (Nat.dvd_prime_pow pp).mp ud
  have missing : ¬ ∀ x ∈ b.divisors, p^e*x ∈ T := by
    intro all
    apply dn
    rw [mul_comm a]
    exact all a (Nat.mem_divisors.mpr ⟨ad,by omega⟩)
  obtain ⟨x,hx,xn,xl⟩ := scaleGap (by positivity : 0 < p^e) low missing
  have le := Nat.mul_le_mul lg (Nat.pow_le_pow_right p0 ej)
  refine ⟨p^e*x,?_,xn,by omega⟩
  rw [mul_comm (p^e) x]
  have dv := Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1 (pow_dvd_pow p ej)
  rw [pow_succ,← mul_assoc]
  have bp : 0 < b*p^j := by positivity
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,
    (Nat.le_of_dvd bp dv).trans_lt (by nlinarith [pp.one_lt])⟩

end Dense105.Layers

open Finset
namespace Dense105.Layers

lemma cop {x : ℕ} (xp : x.Prime) (xl : 11 ≤ x) : x.Coprime 105 := by
  apply xp.coprime_iff_not_dvd.mpr
  intro h
  have dv : x ∣ 3*5*7 := h
  rcases xp.dvd_mul.mp dv with h|h
  · rcases xp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  have := Nat.le_of_dvd (by decide : 0 < 7) h
  omega

lemma scaleNum {A B : ℕ} (e : part A = B) {m : ℕ} (m0 : 0 < m) :
    B*m ≤ part (A*m) := e ▸ scalePart m m0

lemma oneGrowth {p : ℕ} (pp : p.Prime) (lp : 11 ≤ p) (up : p ≤ 67) (i : ℕ) :
    Ready (105*p^(i+1)) 123 := by
  rw [add_comm i]
  have lo := scaleNum (by decide +kernel : part 105 = 87) pp.pos
  apply capacity (x:=1) pp (cop pp lp) (by decide) (by decide +kernel)
      (Nat.mem_properDivisors.mpr (by decide)) j105p _ _ (by simpa using ready_one pp (by omega) up)
  · simp only [pow_succ,pow_zero,one_mul,mul_one]
    nlinarith [Nat.mul_le_mul (Nat.sub_le p 11) up]
  · simp only [pow_succ,pow_zero,one_mul,mul_one]
    by_cases h : p ≤ 39
    · left
      nlinarith
    right
    constructor <;> nlinarith

lemma fiveGrowth (i j : ℕ) : Ready (75*5^i*7^(j+1)) 18 := by
  have f : Ready (21*5^(2+i)) 18 := by
    exact capacity (x:=1) (by decide : Nat.Prime 5) (by decide) (by decide)
      (by decide) (Nat.mem_properDivisors.mpr (by decide)) j21p
      (by decide +kernel) (.inl (by decide +kernel)) readyFive i
  have start : Ready (75*5^i*7^1) 18 := by
    rw [show 75*5^i*7^1 = 21*5^(2+i) by rw [pow_add];ring]
    exact f
  have pow : 1 ≤ 5^i := Nat.one_le_pow _ _ (by decide)
  have lo := scaleNum (by decide +kernel : part 525 = 467) pow
  have l1 := scaleNum (by decide +kernel : part 75 = 49) pow
  have ge : Jump (75*5^i).properDivisors (6*5^i) := by
    cases i with
    | zero => simpa using j75p
    | succ i =>
      rw [show 6*5^(i+1) = 30*5^i by rw [pow_succ];ring]
      exact jPowers (w:=0) (by decide) (by decide) j75d j75p (by decide) (by decide)
        (Nat.zero_le _) (.inl rfl)
  rw [add_comm j]
  apply capacity (x:=1) (by decide) (Nat.Coprime.mul_right (by decide)
    (Nat.Coprime.pow_right _ (by decide))) (by omega) (by omega)
    (Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩) ge _ _ start
  · rw [show 75*5^i*7^1=525*5^i by ring]
    omega
  · left
    rw [show 75*5^i*7^1=525*5^i by ring]
    omega

lemma sevenGrowth {q : ℕ} (qp : q.Prime) (ql : 11 ≤ q) (qu : q ≤ 127)
    (i j : ℕ) : Ready (15*q^(i+1)*7^(2+j)) 123 := by
  have sq : q.Coprime 735 := (cop qp ql).mul_right
    ((cop qp ql).of_dvd_right (by decide : 7 ∣ 105))
  have base : Ready (735*q^(i+1)) 123 := by
    have t : part 735 = 633 := by decide +kernel
    apply start qp sq (by decide) (by omega) (ready_one (by decide : Nat.Prime 7)
      (by decide) (by decide)) (by omega) _ (.inl (by omega))
    rw [eqn]
    omega
  have initSeed : Ready (15*q^(i+1)*7^2) 123 := by
    rw [show 15*q^(i+1)*7^2=735*q^(i+1) by ring]
    exact base
  have pow : 11 ≤ q^(i+1) := ql.trans (by simpa using Nat.pow_le_pow_right qp.pos (by omega : 1 ≤ i+1))
  have lo := scaleNum (by decide +kernel : part 735 = 633) (show 0 < q^(i+1) by omega)
  have l1 := scaleNum (by decide +kernel : part 15 = 9) (show 0 < q^(i+1) by omega)
  have gx : Jump (15*q^(i+1)).properDivisors (2*q^(i+1)) := by
    rw [pow_succ' q i,← mul_assoc 2]
    rw [← pow_succ']
    exact jPowers (w:=0) (by decide) qp j15d j15p (by omega) (by omega)
      (Nat.zero_le _) (.inl rfl)
  apply capacity (x:=q^(i+1)) (by decide)
    (Nat.Coprime.mul_right (by decide) ((sq.of_dvd_right (by decide : 7 ∣ 735)).symm.pow_right _))
    (by omega) (by omega) (Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩) gx _ _ initSeed
  · rw [show 15*q^(i+1)*7^2=735*q^(i+1) by ring]
    omega
  · right
    rw [show 15*q^(i+1)*7^2=735*q^(i+1) by ring]
    constructor <;> omega

end Dense105.Layers

open Finset
namespace Dense105.Layers
lemma pairStep {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p ≠ q)
    (lp : 71 ≤ p) (up : p ≤ 107) (lq : 71 ≤ q) (uq : q ≤ 107)
    (i j : ℕ) (st : Ready (105*p^(i+1)*q) 123) :
    Ready (105*p^(i+1)*q^(j+1)) 123 := by
  have pc := cop pp (by omega)
  have qc := cop qp (by omega)
  have gp : 1 ≤ p^i := Nat.one_le_pow _ _ pp.pos
  have gp1 : 1 ≤ p^(i+1) := Nat.one_le_pow _ _ pp.pos
  have ge := jPowers (j:=i) (g:=22) (w:=192) (by decide) pp j105d j105p (by decide)
    (by omega) (by decide +kernel) (.inr pc)
  have lo := scaleNum (by decide +kernel : part 105 = 87) gp1
  have hl : q^(1+1)*(22*p^i) + (2*123-1) ≤ part (105*p^(i+1)*q^1) := by
    rw [pow_one,pow_succ' p i,← mul_assoc 105,mul_assoc 105,mul_assoc]
    have m := scaleNum (by decide +kernel : part 105 = 87)
      (Nat.mul_pos (Nat.mul_pos pp.pos gp) qp.pos)
    refine le_trans ?_ m
    have t : 22*q + 245 ≤ 87*p := by omega
    have le := Nat.mul_le_mul_right (p^i*q) t
    have u := Nat.mul_pos gp qp.pos
    rw [show q^(1+1)=q*q by ring]
    linarith only [le,u]
  rw [add_comm j]
  apply capacity (x:=1) qp
    (qc.mul_right (((Nat.coprime_primes pp qp).mpr lt).symm.pow_right _))
    (by omega) (by omega) (Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩) ge _ (.inl hl)
    (by simpa using st)
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega : 1 ≤ 22*p^i)) _) hl

lemma twoGrowth {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p < q)
    (lp : 71 ≤ p) (up : p ≤ 89) (uq : q ≤ 107) (i j : ℕ) :
    Ready (105*p^(i+1)*q^(j+1)) 123 := by
  have seed := ready_two pp qp lp up lt uq
  have base : Ready (105*q^(0+1)*p) 123 := by
    rw [zero_add,pow_one,mul_right_comm]
    exact seed
  have h := pairStep qp pp lt.ne' (by omega) uq lp (by omega) 0 i base
  rw [zero_add,pow_one,mul_right_comm] at h
  exact pairStep pp qp lt.ne lp (by omega) (by omega) uq i j h

end Dense105.Layers

open Finset
namespace Dense105.Layers

structure Data (n : ℕ) : Prop where
  cap : n < 10^21
  odd : Odd n
  dv : 105 ∣ n
  nine : ¬ 9 ∣ n
  ab : n.Abundant
  prim : ∀ d ∈ n.properDivisors, d.Deficient
  lo : 123 ≤ part n - n

lemma solved {n : ℕ} (h : Data n) {A L : ℕ} (dv : A ∣ n) (r : Ready A L)
    (size : L ≤ 123) (le : part n - n + L ≤ part A) : n.Pseudoperfect := by
  obtain ⟨S,ss,he⟩ := r.reach _ (size.trans h.lo) le
  have inc := ss.trans (nested dv h.ab.pos)
  refine ⟨h.ab.pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have hs := sum_sdiff (f:=fun d => d) inc
  have ab : n < part n := h.ab
  unfold part weight at *
  omega

lemma balance {b : ℕ} (d : 105 ∣ b) (lo : 525 ≤ b) : b ≤ 2*part b := by
  obtain ⟨k,rfl⟩ := d
  have a := scaleNum (by decide +kernel : part 105 = 87) (by omega : 0 < k)
  omega

lemma remaining {n : ℕ} (h : Data n) (af : Afford) (sp : Special)
    (v A L : ℕ) (lv : 0 < v) (lb : 525 ≤ A) (dv : 105 ∣ A) (eq : A*v=n)
    (hg : Ready A L) (coprime : A.Coprime v)
    (small : L ≤ 123) (tiny : A = 525 → L ≤ 18) : n.Pseudoperfect := by
  induction v using Nat.strong_induction_on generalizing A L with
  | h v ih =>
    by_cases one : v=1
    · rw [one,mul_one] at eq
      subst A
      have ab : n < part n := h.ab
      exact solved h (dvd_refl _) hg small (by omega)
    let p := v.minFac
    have pp : p.Prime := Nat.minFac_prime one
    have pd : p ∣ v := Nat.minFac_dvd _
    have cp := (coprime.of_dvd_right pd).symm
    obtain ⟨a,m,hm,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : v ≠ 0) p pp.ne_one
    have a1 : 1 ≤ a := by
      by_contra! t
      have za : a = 0 := by omega
      simp [za] at e
      exact hm (e ▸ pd)
    have mv : m ∣ v := ⟨p^a,e.trans (mul_comm _ m)⟩
    have m0 := Nat.pos_of_dvd_of_pos mv lv
    have pw : 1 < p^a := pp.one_lt.trans_le (Nat.le_self_pow (by omega) _)
    have lm : m < v := by rw [e];nlinarith
    have next (t : ℕ) (st : t ≤ 123) (rd : Ready (A*p^a) t) : n.Pseudoperfect := by
      have jump : A < A*p^a := by nlinarith
      exact ih m lm (A*p^a) t m0 (by omega) (dvd_mul_of_dvd_left dv _)
        (by rw [mul_assoc,← e,eq]) rd
        ((coprime.of_dvd_right mv).mul_left ((pp.coprime_iff_not_dvd.mpr hm).pow_left _))
        st (by omega)
    by_cases special : A=1155
    · subst A
      by_cases hi : 1144 < p
      · rw [← eq] at h ⊢
        exact sp v (by omega) hi h.cap h.odd h.nine h.ab
          h.prim h.lo
      apply next 3 (by decide)
      exact start pp cp (by decide) (by decide +kernel) ready_1155
        (by rw [show part 1155 = 1149 by decide +kernel];omega)
        (by rw [show full 1155 = 2304 by decide +kernel];omega)
        (by rw [show part 1155 = 1149 by decide +kernel];omega) a
    rcases af n A v h.cap h.odd h.dv h.nine h.ab h.prim lb dv special eq (by omega) with
      ⟨big,low,hi⟩|⟨_,done⟩
    · change 2*p+245 ≤ full A at big
      change p+245 ≤ part A at low
      change 2*p+245 ≤ part A ∨ A+245 ≤ part A+p ∨ A=525 at hi
      apply next L small
      apply start pp cp (by omega) (balance dv lb) hg (by omega) (by omega)
      rcases hi with h|h|a
      · exact .inl (by omega)
      · exact .inr (by omega)
      have lo := tiny a
      rw [a,show part 525 = 467 by decide +kernel]
      omega
    exact solved h ⟨v,eq.symm⟩ hg small (by unfold part at *;omega)
end Dense105.Layers

open Finset
namespace Dense105
open Layers
private lemma splitP {v p : ℕ} (vv : 0 < v) (pp : p.Prime) :
    ∃ a w : ℕ, 0 < w ∧ v = p^a*w ∧ p.Coprime w := by
  obtain ⟨a,w,hw,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd vv.ne' p pp.ne_one
  exact ⟨a,w,Nat.pos_of_dvd_of_pos ⟨p^a,e.trans (mul_comm _ _)⟩ vv,e,
    pp.coprime_iff_not_dvd.mpr hw⟩

private lemma c105 {n v : ℕ} (h : Data n) (dv : 105*v ∣ n)
    (h5 : ¬5 ∣ v) (h7 : ¬7 ∣ v) : Nat.Coprime 105 v := by
  have h3 : ¬3 ∣ v := by
    intro d
    apply h.nine
    exact dvd_trans (show 9 ∣ 105*v from
      Nat.mul_dvd_mul (by decide : 3 ∣ 105) d) dv
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).mul_left
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5)).mul_left
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7)

private lemma fromDvd {n v : ℕ} {p : ℕ} (dv : 105*v ∣ n) (no : ¬105*p ∣ n) : ¬p ∣ v :=
  fun d => no ((Nat.mul_dvd_mul_left _ d).trans dv)

theorem finish {n : ℕ} (cap : n < 10^21) (odd : Odd n) (dv : 105 ∣ n)
    (nine : ¬ 9 ∣ n) (ab : n.Abundant) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (lo : 123 ≤ weight n.properDivisors - n) (h : Cases n) (af : Afford) (sp : Special) :
    n.Pseudoperfect := by
  have H : Data n := ⟨cap,odd,dv,nine,ab,prim,lo⟩
  have pos := ab.pos
  rcases h with ⟨u,eu⟩|⟨q,qp,ql,qu,⟨u,eu⟩,n5⟩|⟨p,pp,pl,pu,⟨u,eu⟩,n5,n7⟩|
    ⟨p,q,pp,qp,pl,pu,pq,qu,⟨u,eu⟩,n5,n7⟩
  · obtain ⟨i,w,w0,ew,c5⟩ := splitP (by omega : 0 < u) (by decide : Nat.Prime 5)
    obtain ⟨j,v,v0,ev,c7⟩ := splitP w0 (by decide : Nat.Prime 7)
    have a : n = 105 * (5*5^i*7^j)*v := by rw [eu,ew,ev];ring
    have d : 105*v ∣ n := by rw [a,mul_right_comm];exact dvd_mul_right _ _
    have f5 := c5.of_dvd_right (show v ∣ w from ⟨_,ev.trans (mul_comm _ _)⟩)
    have c := c105 H d ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mp f5)
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mp c7)
    have r := fiveGrowth i j
    rw [show 75*5^i*7^(j+1)=105*(5*5^i*7^j) by rw [pow_succ];ring] at r
    have lb : 525 ≤ 105*(5*5^i*7^j) :=
      le_trans (Nat.le_mul_of_pos_right 525 (by positivity : 0 < 5^i*7^j)) (le_of_eq (by ring))
    exact remaining H af sp v _ _ v0 lb (dvd_mul_right _ _) a.symm r
      (c.mul_left ((f5.mul_left (f5.pow_left i)).mul_left (c7.pow_left j))) (by decide) (by omega)
  · have u0 := Nat.pos_of_dvd_of_pos (show u ∣ n from ⟨_,eu.trans (mul_comm _ _)⟩) pos
    obtain ⟨i,w,w0,ew,cq⟩ := splitP u0 qp
    obtain ⟨j,v,v0,ev,c7⟩ := splitP w0 (by decide : Nat.Prime 7)
    have a : n = 105 * (7*q^(i+1)*7^j)*v := by rw [eu,ew,ev,pow_succ];ring
    have d : 105*v ∣ n := by rw [a,mul_right_comm];exact dvd_mul_right _ _
    have fq := cq.of_dvd_right (show v ∣ w from ⟨_,ev.trans (mul_comm _ _)⟩)
    have c := c105 H d (fromDvd (p:=5) d n5)
      ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mp c7)
    have r := sevenGrowth qp ql qu i j
    rw [show 15*q^(i+1)*7^(2+j)=105*(7*q^(i+1)*7^j) by rw [pow_add 7];ring] at r
    have q0 := qp.pos
    have lb : 735 ≤ 105*(7*q^(i+1)*7^j) :=
      le_trans (Nat.le_mul_of_pos_right 735 (by positivity : 0 < q^(i+1)*7^j)) (le_of_eq (by ring))
    exact remaining H af sp v _ _ v0 (by omega) (dvd_mul_right _ _) a.symm r
      (c.mul_left ((c7.mul_left (fq.pow_left _)).mul_left (c7.pow_left _))) (by decide) (by omega)
  · have u0 := Nat.pos_of_dvd_of_pos (show u ∣ n from ⟨_,eu.trans (mul_comm _ _)⟩) pos
    obtain ⟨i,v,v0,ev,cp⟩ := splitP u0 pp
    have a : n = 105 * p^(i+1)*v := by rw [eu,ev,pow_succ];ring
    have d : 105*v ∣ n := by rw [a,mul_right_comm];exact dvd_mul_right _ _
    have c := c105 H d (fromDvd (p:=5) d n5) (fromDvd (p:=7) d n7)
    have lb := pl.trans (Nat.le_self_pow (by omega : i+1 ≠ 0) p)
    exact remaining H af sp v (105*p^(i+1)) _ v0 (by omega) (dvd_mul_right _ _) a.symm
      (oneGrowth pp pl pu i) (c.mul_left (cp.pow_left _)) (by decide) (by omega)
  · have u0 := Nat.pos_of_dvd_of_pos (show u ∣ n from ⟨_,eu.trans (mul_comm _ _)⟩) pos
    obtain ⟨i,w,w0,ew,cp⟩ := splitP u0 pp
    obtain ⟨j,v,v0,ev,cq⟩ := splitP w0 qp
    have a : n = 105 * (p^(i+1)*q^(j+1))*v := by rw [eu,ew,ev,pow_succ,pow_succ];ring
    have d : 105*v ∣ n := by rw [a,mul_right_comm];exact dvd_mul_right _ _
    have fp := cp.of_dvd_right (show v ∣ w from ⟨_,ev.trans (mul_comm _ _)⟩)
    have c := c105 H d (fromDvd (p:=5) d n5) (fromDvd (p:=7) d n7)
    have r := twoGrowth pp qp pq pl pu qu i j
    rw [mul_assoc] at r
    have lb := (pl.trans (Nat.le_self_pow (by omega : i+1 ≠ 0) p)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos qp.pos (j+1)))
    exact remaining H af sp v (105*(p^(i+1)*q^(j+1))) _ v0 (by omega) (dvd_mul_right _ _)
      a.symm r (c.mul_left ((fp.pow_left _).mul_left (cq.pow_left _))) (by decide) (by omega)
end Dense105

open Finset
namespace Dense1155
abbrev total (s : Finset ℕ) := ∑ d ∈ s, d
abbrev full (a : ℕ) := total a.divisors
abbrev part (a : ℕ) := total a.properDivisors
abbrev excess (m : ℕ) := part (1155*m) - 1155*m

structure Inputs (m : ℕ) : Prop where
  many : 1 < m
  cap : 1155*m < 10^21
  odd : Odd m
  abundant : (1155*m).Abundant
  primitive : ∀ d ∈ (1155*m).properDivisors, d.Deficient
  least : 1144 < m.minFac
  large : 123 ≤ excess m

structure Pair (p q : ℕ) : Prop where
  pp : p.Prime
  qp : q.Prime
  lo : 1145 ≤ p
  pq : p < q
  pmax : p ≤ 1930
  qmax : q ≤ 2320
  ratio : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ 1155*p*q^k < 10^21 ∧
    385*(p-1)*(q-1)^k < 384*p*q^k

def seed (p q : ℕ) : Finset ℕ :=
  let D := (1155 : ℕ).divisors
  D ∪ D.image (p * ·) ∪ D.image (q * ·)

def Hit (S : Finset ℕ) (E : ℕ) : Prop :=
  ∃ s ⊆ S \ (1155 : ℕ).properDivisors, ∃ r : ℕ,
    total s + r = E ∧ r ≤ 1149 ∧ r ≠ 2 ∧ r ≠ 1147

def Dense (S : Finset ℕ) : Prop := ∀ t : ℕ, 6800 ≤ t → t + 6800 ≤ total S → Hit S t

def Extract : Prop := ∀ m, Inputs m → ∃ p q a b v : ℕ, Pair p q ∧
  1 ≤ a ∧ 1 ≤ b ∧ 0 < v ∧ m = p^a*q^b*v ∧ (∀ r : ℕ, r.Prime → r ∣ v → q < r)

def SeedCertificate : Prop := ∀ p q, Pair p q →
  2*p*q + 13600 ≤ 2304*(1+p+q) ∧ Dense (seed p q)

def SmallCertificate : Prop := ∀ m, Inputs m → excess m < 6800 →
  Hit (1155*m).properDivisors (excess m)

def Finish : Prop := Extract → SeedCertificate → SmallCertificate →
  ∀ m, Inputs m → Hit (1155*m).properDivisors (excess m)
end Dense1155


open Finset
namespace Dense1155

lemma extractBlock {v : ℕ} (hv : 1 < v) :
    ∃ p a w : ℕ, p = v.minFac ∧ p.Prime ∧ 1 ≤ a ∧ 0 < w ∧ v = p^a*w ∧
        ¬ p ∣ w ∧ (∀ r : ℕ, r.Prime → r ∣ w → p < r) := by
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ v := Nat.minFac_dvd v
  obtain ⟨a,w,hw,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v ≠ 0 by omega) p pp.ne_one
  refine ⟨p,a,w,rfl,pp,?_,?_,he,hw,?_⟩
  · by_contra! h
    have ha : a = 0 := by omega
    simp [ha] at he
    exact hw (he ▸ pd)
  · rw [he] at hv
    exact Nat.pos_of_mul_pos_left (by omega : 0 < p^a*w)
  · intro r hr hd
    have dd : r ∣ v := by rw [he]; exact dvd_mul_of_dvd_right hd _
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le dd) (by
      exact fun e => hw (e.symm ▸ hd))

lemma eulerLayer {p q a w : ℕ} (hp : p.Prime) (hw : ¬ p ∣ w)
    (hq : 2 ≤ q) (hl : q ≤ p) :
    (q-1) * full (p^a*w) ≤ q * p^a * full w := by
  have cp := (hp.coprime_iff_not_dvd.mpr hw).pow_left a
  have g : (p-1) * full (p^a) + 1 = p * p^a := by
    unfold full total
    rw [Nat.sum_divisors_prime_pow hp, mul_comm, mul_comm p, ← pow_succ]
    have h := geom_sum_mul_add (p-1) (a+1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact h
  have h : (q-1) * full (p^a) ≤ q * p^a := by
    apply le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    have m : (q-1)*p ≤ (p-1)*q := by
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm q]
      omega
    calc
      _ = (q-1)*((p-1)*full (p^a)) := by ring
      _ ≤ (q-1)*(p*p^a) := Nat.mul_le_mul_left _ (by omega)
      _ = (q-1)*p*p^a := by ring
      _ ≤ (p-1)*q*p^a := Nat.mul_le_mul_right _ m
      _ = _ := by ring
  have e : full (p^a*w) = full (p^a) * full w := cp.sum_divisors_mul
  rw [e, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

lemma tailRatio (k q v : ℕ) (hq : 2 ≤ q) (hv : 0 < v)
    (hl : ∀ p : ℕ, p.Prime → p ∣ v → q ≤ p) (hs : v < q^(k+1)) :
    (q-1)^k * full v ≤ q^k * v := by
  induction k generalizing v with
  | zero =>
    by_cases e : v = 1
    · simp [e,full,total]
    have h := hl _ (Nat.minFac_prime e) (Nat.minFac_dvd v)
    have b := Nat.le_of_dvd hv (Nat.minFac_dvd v)
    rw [pow_one] at hs
    omega
  | succ k ih =>
    by_cases h : v = 1
    · simpa [h,full,total] using Nat.pow_le_pow_left (Nat.sub_le q 1) (k+1)
    obtain ⟨p,a,w,ep,pp,ha,hw,he,hn,hm⟩ := extractBlock (show 1 < v by omega)
    have u := hl _ pp (ep.symm ▸ Nat.minFac_dvd v : p ∣ v)
    have pa : q ≤ p^a := u.trans (Nat.le_self_pow (by omega) _)
    have ws : w < q^(k+1) := by
      by_contra! z
      rw [he,pow_succ q (k+1),mul_comm (q^(k+1))] at hs
      exact hs.not_ge (Nat.mul_le_mul pa z)
    have b := ih w hw (fun r hr d => u.trans (hm r hr d).le) ws
    rw [he,pow_succ,pow_succ]
    calc
      _ = (q-1)^k*((q-1)*full (p^a*w)) := by ring
      _ ≤ (q-1)^k*(q*p^a*full w) := Nat.mul_le_mul_left _ (eulerLayer pp hn hq u)
      _ = q*p^a*((q-1)^k*full w) := by ring
      _ ≤ q*p^a*(q^k*w) := Nat.mul_le_mul_left _ b
      _ = _ := by ring

lemma ratioCmp {p p₀ : ℕ} (hp : p₀ ≤ p) : p * (p₀-1) ≤ (p-1) * p₀ := by
  rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]
  omega

lemma cutoffPair {p q k p₀ q₀ : ℕ} (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (lp : 2 ≤ p₀) (lq : 2 ≤ q₀)
    (bound : 10^21 ≤ 1155*p₀*q₀^5)
    (bad : 384*p₀*q₀^4 ≤ 385*(p₀-1)*(q₀-1)^4)
    (cap : 1155*p*q^k < 10^21)
    (ratio : 385*(p-1)*(q-1)^k < 384*p*q^k) : False := by
  have h : k ≤ 4 := by
    by_contra! e
    apply cap.not_ge
    exact bound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
      ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have B : q^k*(q₀-1)^4 ≤ (q-1)^k*q₀^4 := by
    have g := Nat.pow_le_pow_left (ratioCmp hq) k
    rw [mul_pow,mul_pow] at g
    have w := Nat.mul_le_mul g (Nat.pow_le_pow_left (Nat.sub_le q₀ 1) (4-k))
    rw [mul_assoc,mul_assoc ((q-1)^k),← pow_add,← pow_add,Nat.add_sub_of_le h] at w
    exact w
  have pos : 0 < (p₀-1)*(q₀-1)^4 := by
    have a : 0 < p₀-1 := by omega
    have b : 0 < q₀-1 := by omega
    positivity
  have u := Nat.mul_le_mul (ratioCmp hp) B
  apply (Nat.mul_lt_mul_of_pos_right ratio pos).not_ge
  calc
    _ = 384*(p*(p₀-1)*(q^k*(q₀-1)^4)) := by ring
    _ ≤ 384*((p-1)*p₀*((q-1)^k*q₀^4)) := Nat.mul_le_mul_left _ u
    _ = (384*p₀*q₀^4)*((p-1)*(q-1)^k) := by ring
    _ ≤ (385*(p₀-1)*(q₀-1)^4)*((p-1)*(q-1)^k) := Nat.mul_le_mul_right _ bad
    _ = _ := by ring

lemma fromBounds {p q k : ℕ} (pp : p.Prime) (qp : q.Prime) (lo : 1145 ≤ p)
    (sep : p < q) (hk : 1 ≤ k) (cap : 1155*p*q^k < 10^21)
    (ratio : 385*(p-1)*(q-1)^k < 384*p*q^k) : Pair p q := by
  have hi : k ≤ 4 := by
    by_contra! e
    apply cap.not_ge
    exact le_trans (by decide : 10^21 ≤ 1155*1145*1145^5)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ lo) ((Nat.pow_le_pow_left (lo.trans sep.le) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))
  refine ⟨pp,qp,lo,sep,?_,?_,k,hk,hi,cap,ratio⟩
  · by_contra! e
    exact cutoffPair (by omega : 1931 ≤ p) (by omega : 1932 ≤ q)
      (by decide) (by decide) (by decide) (by decide) cap ratio
  · by_contra! e
    exact cutoffPair lo (by omega : 2321 ≤ q)
      (by decide) (by decide) (by decide) (by decide) cap ratio

lemma mul1155Ratio {m : ℕ} (h : Inputs m) : 385*m < 384*full m := by
  have co : Nat.Coprime 1155 m := by
    apply Nat.coprime_of_dvd
    intro k hk hd hm
    have mf := Nat.minFac_le_of_dvd hk.two_le hm
    have lo := h.least
    change k ∣ 105*11 at hd
    rcases hk.dvd_mul.mp hd with a|a
    · have := Nat.le_of_dvd (by decide : 0 < 105) a
      omega
    have := Nat.le_of_dvd (by decide : 0 < 11) a
    omega
  have e : full (1155*m) = full 1155 * full m := co.sum_divisors_mul
  have w : full 1155 = 2304 := by decide +kernel
  rw [w] at e
  have e₁ : full (1155*m) = part (1155*m) + 1155*m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have e₂ : 1155*m < part (1155*m) := h.abundant
  omega

theorem extracted : Extract := by
  intro m hm
  obtain ⟨p,a,u,ep,pp,ha,hu,he,hnu,hmn⟩ := extractBlock hm.many
  have lo : 1145 ≤ p := ep.symm ▸ hm.least
  have er := eulerLayer (a:=a) pp hnu pp.two_le le_rfl
  have main : 385*(p-1)*u < 384*p*full u := by
    have ab := mul1155Ratio hm
    rw [he] at ab
    have t : 0 < p-1 := by omega
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p^a))
    calc
      _ = (p-1)*(385*(p^a*u)) := by ring
      _ < (p-1)*(384*full (p^a*u)) := Nat.mul_lt_mul_of_pos_left ab t
      _ = 384*((p-1)*full (p^a*u)) := by ring
      _ ≤ 384*(p*p^a*full u) := Nat.mul_le_mul_left _ er
      _ = _ := by ring
  have hu' : 1 < u := by
    by_contra! hu'
    have : u = 1 := by omega
    rw [this] at main
    have e : full 1 = 1 := by simp [full,total]
    rw [e] at main
    omega
  obtain ⟨q,b,v,eq,qp,hb,hv,hue,_,hvm⟩ := extractBlock hu'
  have qd : q ∣ u := eq.symm ▸ Nat.minFac_dvd u
  have sep := hmn q qp qd
  let k := Nat.log q u
  have low : q^k ≤ u := Nat.pow_log_le_self q hu.ne'
  have high : u < q^(k+1) := Nat.lt_pow_succ_log_self qp.one_lt u
  have hk : 1 ≤ k := by
    by_contra! e
    have hx : k = 0 := by omega
    rw [hx,pow_one] at high
    exact high.not_ge (Nat.le_of_dvd hu qd)
  have cap : 1155*p*q^k < 10^21 := by
    have c := hm.cap
    rw [he,← mul_assoc] at c
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 1155
      (Nat.le_self_pow (show a ≠ 0 by omega) p)) low) c
  have all : ∀ r : ℕ, r.Prime → r ∣ u → q ≤ r := by
    intro r pr hd
    rw [eq]
    exact Nat.minFac_le_of_dvd pr.two_le hd
  have ratio : 385*(p-1)*(q-1)^k < 384*p*q^k := by
    have W := tailRatio k q u qp.two_le hu all high
    have t : 0 < (q-1)^k := pow_pos (by omega) _
    apply lt_of_mul_lt_mul_right _ hu.le
    calc
      _ = (q-1)^k*(385*(p-1)*u) := by ring
      _ < (q-1)^k*(384*p*full u) := Nat.mul_lt_mul_of_pos_left main t
      _ = 384*p*((q-1)^k*full u) := by ring
      _ ≤ 384*p*(q^k*u) := Nat.mul_le_mul_left _ W
      _ = _ := by ring
  refine ⟨p,q,a,b,v,fromBounds pp qp lo sep hk cap ratio,ha,hb,hv,?_,hvm⟩
  rw [he,hue,mul_assoc]

end Dense1155


open Finset
namespace Dense1155
structure Tiny (m : ℕ) : Prop extends Inputs m where
  small : excess m < 6800

structure Stage (m u s last v : ℕ) : Prop where
  base : Tiny m
  pos : 0 < v
  prod : m = u*v
  rough : ∀ p : ℕ, p.Prime → p ∣ v → last < p
  equation : 385*u*v + excess m/6 = 384*s*full v
  rem : excess m % 12 = 6

lemma tiny_eq {m : ℕ} (h : Tiny m) :
    385*m + excess m/6 = 384*full m ∧ excess m % 12 = 6 ∧ 0 < excess m := by
  have co : Nat.Coprime 1155 m := by
    apply Nat.coprime_of_dvd
    intro k hk hd hm
    have mf := Nat.minFac_le_of_dvd hk.two_le hm
    have lo := h.least
    change k ∣ 105*11 at hd
    rcases hk.dvd_mul.mp hd with a|a
    · have := Nat.le_of_dvd (by decide : 0 < 105) a
      omega
    have := Nat.le_of_dvd (by decide : 0 < 11) a
    omega
  have e : full (1155*m) = full 1155 * full m := co.sum_divisors_mul
  have w : full 1155 = 2304 := by decide +kernel
  rw [w] at e
  have e₁ : full (1155*m) = part (1155*m) + 1155*m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have e₂ : 1155*m < part (1155*m) := h.abundant
  obtain ⟨t,ht⟩ := h.odd
  unfold excess
  omega

lemma tiny_start {m p q a b v : ℕ} (h : Tiny m) (hv : 0 < v) (eq : m = p^a*q^b*v)
    (hp : Pair p q) (hr : ∀ r : ℕ, r.Prime → r ∣ v → q < r) :
    Stage m (p^a*q^b) (full (p^a)*full (q^b)) q v := by
  have pco : p.Coprime v :=
    hp.pp.coprime_iff_not_dvd.mpr (fun d => (hr _ hp.pp d).not_ge hp.pq.le)
  have qco : q.Coprime v :=
    hp.qp.coprime_iff_not_dvd.mpr (fun d => (hr _ hp.qp d).false)
  have pq := (Nat.coprime_primes hp.pp hp.qp).mpr hp.pq.ne
  have h₁ : full (p^a*q^b) = full (p^a)*full (q^b) :=
    ((pq.pow_left a).pow_right b).sum_divisors_mul
  have h₂ : full m = full (p^a*q^b)*full v := by
    rw [eq]
    exact ((pco.pow_left a).mul_left (qco.pow_left b)).sum_divisors_mul
  obtain ⟨h₃,h₄,_⟩ := tiny_eq h
  refine ⟨h,hv,eq,hr,?_,h₄⟩
  rw [h₂,h₁] at h₃
  rw [mul_assoc 385,← eq,mul_assoc 384]
  exact h₃

lemma Stage.next {m u s l v r a w : ℕ} (h : Stage m u s l v) (hr : r.Prime) (hw : 0 < w)
    (eq : v = r^a*w) (hrw : ∀ p : ℕ, p.Prime → p ∣ w → r < p) :
    Stage m (u*r^a) (s*full (r^a)) r w := by
  have cp := hr.coprime_iff_not_dvd.mpr (show ¬ r ∣ w from fun d => (hrw _ hr d).false)
  have H : full v = full (r^a)*full w := by
    rw [eq]
    exact (cp.pow_left a).sum_divisors_mul
  refine ⟨h.base,hw,?_,hrw,?_,h.rem⟩
  · rw [h.prod,eq,mul_assoc]
  · have h' := h.equation
    rw [H,eq] at h'
    simpa only [mul_assoc] using h'

lemma Stage.cut {m u s l v L k : ℕ} (h : Stage m u s l v) (_hv : 1 < v) (hn : ¬v.Prime)
    (hl : 2 ≤ L) (hc : 1155*u*L^2 ≥ 10^21 ∨
      (1155*u*L^(k+1) ≥ 10^21 ∧ 385*u*(L-1)^k ≥ 384*s*L^k)) : v.minFac < L := by
  by_contra! t
  have c := h.base.cap
  rw [h.prod,← mul_assoc] at c
  rcases hc with hx | ⟨hx,hy⟩
  · exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left t 2).trans
      (Nat.minFac_sq_le_self h.pos hn))))
  have vs : v < L^(k+1) := by
    by_contra! bad
    exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ bad))
  have b := tailRatio k L v hl h.pos (Nat.le_minFac.mp (Or.inr t)) vs
  have e : 385*u*v < 384*s*full v := by
    have a := h.equation
    have f := h.rem
    omega
  have pos : 0 < (L-1)^k := pow_pos (by omega) _
  apply (Nat.mul_lt_mul_of_pos_right e pos).not_ge
  calc
    _ = 384*s*((L-1)^k*full v) := by ring
    _ ≤ 384*s*(L^k*v) := Nat.mul_le_mul_left _ b
    _ = 384*s*L^k*v := by ring
    _ ≤ 385*u*(L-1)^k*v := Nat.mul_le_mul_right _ hy
    _ = _ := by ring

end Dense1155


namespace Dense1155

-- Propose a positive multiplier. Only its checked inequality is used below.
def witnessZ (B V t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | k+1,x,y,z,w =>
    if x*V+t*z < B then z else
      let r := y % x
      let j := w + y / x * z
      if r == 0 then 0 else
        witnessZ B V t k (x % r) r (z + x/r*j) j

def clear (u s t : ℕ) : Bool :=
  let A := 385*u
  let B := 384*s
  let V := (10^21-1)/(1155*u)
  let z := witnessZ B V t 14 (A-B) B 1 0
  decide (0 < z ∧ (A*z % B)*V+t*z < B)

def terminal (u s w : ℕ) : Bool :=
  clear u s 1134 || (List.range' 21 1113).all (fun t =>
    decide (t%2=0 ∨ w.testBit (6*t) = true ∨ ¬ Nat.gcd (385*u) (384*s) ∣ t) || clear u s t)

def tinyPrime (A B w : ℕ) : Bool :=
  decide (1134 ≤ B%(A-B)) || (List.range' 21 1113).all (fun t =>
    decide (t%2=0 ∨ w.testBit (6*t) = true ∨ B%(A-B) ≠ t%(A-B)))

lemma Stage.tinyRange {m u s l v : ℕ} (h : Stage m u s l v) :
    excess m/6 ∈ List.range' 21 1113 := by
  apply List.mem_range'.mpr
  have a := h.base.large
  have b := h.base.small
  have c := h.rem
  exact ⟨excess m/6-21,by omega,by omega⟩

lemma Stage.abundant_fail {m u s l v : ℕ} (h : Stage m u s l v)
    (hx : 385*u+1134 ≤ 384*s) : False := by
  have eq : full v = part v + v := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have g := Nat.mul_le_mul hx (show v ≤ full v by omega)
  rw [add_mul] at g
  have e := h.equation
  have c := h.base.small
  have a := h.pos
  omega

lemma Stage.no_clear {m u s l v t : ℕ} (h : Stage m u s l v)
    (ht : excess m/6 ≤ t) (ok : clear u s t = true) : False := by
  let V := (10^21-1)/(1155*u)
  let z := witnessZ (384*s) V t 14 (385*u-384*s) (384*s) 1 0
  have a : 0 < z ∧ (385*u*z % (384*s))*V + t*z < 384*s :=
    of_decide_eq_true ok
  have mpos := h.base.many
  have upos : 0 < u := by
    by_contra! e
    have he := h.prod
    have : u = 0 := by omega
    rw [this,zero_mul] at he
    omega
  have bound : v ≤ V := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 1155*u)).mpr
    rw [mul_comm v, mul_assoc, ← h.prod]
    have := h.base.cap
    omega
  have d : (384*s) ∣ (385*u*z % (384*s))*v + excess m/6*z := by
    apply (((Nat.mod_modEq (385*u*z) (384*s)).mul_right v).add_right
      (excess m/6*z)).dvd_iff (dvd_refl _) |>.mpr
    rw [mul_right_comm (385*u) z v, ← add_mul, h.equation, mul_assoc (384*s)]
    exact dvd_mul_right _ _
  have e := h.rem
  have pos := Nat.mul_pos (by omega : 0 < excess m/6) a.1
  have low := Nat.le_of_dvd (Nat.add_pos_right _ pos) d
  exact a.2.not_ge (low.trans (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
    (Nat.mul_le_mul_right _ ht)))

lemma Stage.terminal_fail {m u s l v w : ℕ} (h : Stage m u s l v)
    (_defi : 384*s < 385*u) (miss : w.testBit (excess m) = false)
    (ok : terminal u s w = true) : False := by
  simp only [terminal, Bool.or_eq_true] at ok
  rcases ok with e|e
  · have := h.base.small
    exact h.no_clear (by omega) e
  have g := List.all_eq_true.mp e (excess m/6) h.tinyRange
  simp only [Bool.or_eq_true] at g
  rcases g with b|b
  · have r := h.rem
    rcases of_decide_eq_true b with f|f|f
    · omega
    · have eq : 6*(excess m/6) = excess m := by omega
      rw [eq,miss] at f
      contradiction
    · apply f
      have h' := Nat.gcd_dvd_left (385*u) (384*s)
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h' v)).mpr
      rw [h.equation]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  · exact h.no_clear le_rfl b

lemma Stage.not_prime {m u s l v w : ℕ} (h : Stage m u s l v)
    (defi : 384*s < 385*u) (miss : w.testBit (excess m) = false)
    (ok : tinyPrime (385*u) (384*s) w = true) : ¬ v.Prime := by
  intro pr
  have eq : 384*s % (385*u-384*s) = (excess m/6) % (385*u-384*s) := by
    have a := h.equation
    have b : full v = v+1 := pr.sum_divisors
    rw [b,mul_add,mul_one] at a
    have d : (385*u-384*s)*v + excess m/6 = 384*s := by
      have t := Nat.mul_le_mul_right v defi.le
      rw [Nat.sub_mul]
      omega
    conv_lhs => lhs; rw [← d]
    simp
  simp only [tinyPrime, Bool.or_eq_true] at ok
  rcases ok with e|e
  · have f := of_decide_eq_true e
    have b := Nat.mod_le (excess m/6) (385*u-384*s)
    have a := h.base.small
    omega
  have g := List.all_eq_true.mp e (excess m/6) h.tinyRange
  have r := h.rem
  rcases of_decide_eq_true g with f|f|f
  · omega
  · have a : 6*(excess m/6) = excess m := by omega
    rw [a,miss] at f
    contradiction
  · exact f eq

end Dense1155


open Finset
namespace Dense1155

lemma Hit.mono {S T : Finset ℕ} {E : ℕ} (h : Hit S E) (st : S ⊆ T) : Hit T E := by
  obtain ⟨s,hs,r,hr⟩ := h
  refine ⟨s,?_,r,hr⟩
  intro d hd
  obtain ⟨l,n⟩ := mem_sdiff.mp (hs hd)
  exact mem_sdiff.mpr ⟨st l,n⟩

lemma Dense.insert {S : Finset ℕ} {x : ℕ} (h : Dense S) (ne : x ∉ S)
    (out : x ∉ (1155 : ℕ).properDivisors) (bound : x + 13599 ≤ total S) : Dense (Insert.insert x S) := by
  intro t lo hi
  have add : total (Insert.insert x S) = x + total S := sum_insert ne
  rw [add] at hi
  by_cases small : t + 6800 ≤ total S
  · exact (h t lo small).mono (subset_insert _ _)
  obtain ⟨s,hs,r,he,hr⟩ := h (t-x) (by omega) (by omega)
  have nx : x ∉ s := fun hx => ne (mem_sdiff.mp (hs hx)).1
  refine ⟨Insert.insert x s,?_,r,?_,hr⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hmem
    · exact mem_sdiff.mpr ⟨mem_insert_self ..,out⟩
    obtain ⟨l,n⟩ := mem_sdiff.mp (hs hmem)
    exact mem_sdiff.mpr ⟨mem_insert_of_mem l,n⟩
  have eq : total (Insert.insert x s) = x + total s := sum_insert nx
  omega
end Dense1155

open Finset
namespace Dense1155.Layers
lemma eqn (a : ℕ) : full a = part a + a :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self
lemma co1155 {m : ℕ} (hm : 107 ≤ m.minFac) : Nat.Coprime 1155 m := by
  apply Nat.coprime_of_dvd
  intro k hk hkd hkm
  have h1 := Nat.minFac_le_of_dvd hk.two_le hkm
  have h2 : k ∣ 105*11 := hkd
  rcases hk.dvd_mul.mp h2 with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 105) h
    omega
  have := Nat.le_of_dvd (by decide : 0 < 11) h
  omega

lemma s1155 {m : ℕ} (hm : Nat.Coprime 1155 m) : full (1155*m) = 2304*full m := by
  have h₀ : full 1155 = 2304 := by decide +kernel
  exact hm.sum_divisors_mul.trans (congrArg (· * full m) h₀)

lemma ample {u : ℕ} (hc : Nat.Coprime 1155 u) : 1149*u ≤ part (1155*u) := by
  have := s1155 hc
  rw [eqn, eqn] at this
  omega

def Gap (D : Finset ℕ) (b : ℕ) : Prop := ∀ S : Finset ℕ, ¬ D ⊆ S →
  ∃ x ∈ D, x ∉ S ∧ x ≤ total S + b

def Grows (A B : Finset ℕ) : Prop := A ⊆ B ∧
  ∀ S : Finset ℕ, A ⊆ S → ¬ B ⊆ S → ∃ x ∈ B, x ∉ S ∧ x + 13599 ≤ total S

structure Ready (S : Finset ℕ) : Prop where
  inc : (1155 : ℕ).properDivisors ⊆ S
  dense : Dense S
  gap : Gap S 6

lemma monoSum {S T : Finset ℕ} (h : S ⊆ T) : total S ≤ total T := sum_le_sum_of_subset h

lemma gap1155 : Gap (1155 : ℕ).properDivisors 2 := Dense105.ready_1155.gap

lemma scaled {c : ℕ} {S T : Finset ℕ} (cp : 0 < c)
    (hs : ∀ d ∈ T, c*d ∈ S) (a : Finset ℕ) (ha : a ⊆ S)
    (dis : ∀ d ∈ T, c*d ∉ a) :
    total a + c * total T ≤ total S := by
  have union : a ∪ (T.image (c * ·)) ⊆ S := union_subset ha (by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact hs d hd)
  have adj : Disjoint a (T.image (c * ·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    exact dis d hd hx
  have h := monoSum union
  unfold total at *
  rw [sum_union adj, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left cp he)] at h
  rwa [mul_sum]

lemma Grows.apply {A B : Finset ℕ} (h : Grows A B) (r : Ready A) : Ready B := by
  classical
  refine ⟨Subset.trans r.inc h.1, ?_, ?_⟩
  · let U := B.powerset.filter (fun S => A ⊆ S ∧ Dense S)
    have hu : U.Nonempty :=
      ⟨A,mem_filter.mpr ⟨mem_powerset.mpr h.1,Subset.refl _,r.dense⟩⟩
    obtain ⟨S,hS,best⟩ := exists_max_image U card hu
    obtain ⟨ss,inc,ds⟩ := mem_filter.mp hS
    have sub := mem_powerset.mp ss
    by_cases all : B ⊆ S
    · exact (Subset.antisymm sub all) ▸ ds
    obtain ⟨x,hx,xn,bound⟩ := h.2 S inc all
    have out : x ∉ (1155 : ℕ).properDivisors := fun hx => xn (inc (r.inc hx))
    have ex : insert x S ∈ U :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,sub⟩),
        Subset.trans inc (subset_insert _ _),ds.insert xn out bound⟩
    have big := best _ ex
    rw [card_insert_of_notMem xn] at big
    omega
  intro S hn
  by_cases t : A ⊆ S
  · obtain ⟨x,hx,nx,l⟩ := h.2 _ t hn
    exact ⟨x,hx,nx,by omega⟩
  obtain ⟨x,hx,nx,l⟩ := r.gap _ t
  exact ⟨x,h.1 hx,nx,l⟩

lemma gapFull : Gap (1155 : ℕ).divisors 6 := by
  intro S h
  by_cases proper : (1155 : ℕ).properDivisors ⊆ S
  · have he : (1155 : ℕ).divisors = insert 1155 (1155 : ℕ).properDivisors := by decide +kernel
    rw [he,insert_subset_iff] at h
    have ht : 1149 ≤ total S := by
      have := monoSum proper
      rwa [show total (1155 : ℕ).properDivisors = 1149 from by decide +kernel] at this
    exact ⟨1155,Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩,fun hs => h ⟨hs,proper⟩,by omega⟩
  obtain ⟨x,hx,nx,l⟩ := gap1155 S proper
  exact ⟨x,Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hx).1,by decide⟩,nx,by omega⟩

lemma scaleGap {D S : Finset ℕ} {x g : ℕ} (x0 : 0 < x)
    (hg : Gap D g) (notall : ¬ ∀ d ∈ D, x*d ∈ S) :
    ∃ d ∈ D, x*d ∉ S ∧ x*d ≤ total S + g*x := by
  let T := D.filter (fun d => x*d ∈ S)
  have missing : ¬ D ⊆ T := fun all => notall (fun _ hd => (mem_filter.mp (all hd)).2)
  obtain ⟨d,hd,dm,le⟩ := hg _ missing
  have b := scaled (T:=T) x0 (S:=S) (fun _ he => (mem_filter.mp he).2)
    ∅ (empty_subset _) (by simp)
  have ob := Nat.mul_le_mul_left x le
  rw [mul_add,mul_comm x g] at ob
  exact ⟨d,hd,fun he => dm (mem_filter.mpr ⟨hd,he⟩),by omega⟩

lemma shiftHit {S T : Finset ℕ} (inc : (1155 : ℕ).properDivisors ⊆ T)
    (h : Hit S (total T + 1)) : ∃ d ∈ S, d ∉ T ∧ d ≤ total T+1 := by
  obtain ⟨s,hs,r,he,hr,-⟩ := h
  have no : ¬ s ⊆ T := by
    intro all
    have sub : s ∪ (1155 : ℕ).properDivisors ⊆ T := union_subset all inc
    have dis : Disjoint s (1155 : ℕ).properDivisors :=
      disjoint_left.mpr fun _ hd => (mem_sdiff.mp (hs hd)).2
    have a := monoSum sub
    have rewrite : total (s ∪ (1155 : ℕ).properDivisors) = total s + 1149 := by
      unfold total
      rw [sum_union dis,show (∑ d ∈ (1155 : ℕ).properDivisors,d) = 1149 from by decide +kernel]
    omega
  obtain ⟨d,hd,m⟩ := not_subset.mp no
  have le : d ≤ total s := by simpa [total] using monoSum (singleton_subset_iff.mpr hd)
  exact ⟨d,(mem_sdiff.mp (hs hd)).1,m,by omega⟩
end Dense1155.Layers

open Finset
namespace Dense1155.Layers

variable {p q : ℕ}

lemma cop (x : ℕ) (xp : x.Prime) (xl : 1145 ≤ x) : x.Coprime 1155 := by
  apply xp.coprime_iff_not_dvd.mpr
  intro h
  rcases xp.dvd_mul.mp (show x ∣ 105*11 from h) with t|t
  · have := Nat.le_of_dvd (by decide : 0 < 105) t
    omega
  have := Nat.le_of_dvd (by decide : 0 < 11) t
  omega

lemma seedDef (h : Pair p q) : total (seed p q) = 2304*(1+p+q) := by
  let D := (1155 : ℕ).divisors
  have p0 := h.pp.pos
  have q0 := h.qp.pos
  have pco := cop p h.pp h.lo
  have qco := cop q h.qp (h.lo.trans h.pq.le)
  have pp : Disjoint D (D.image (p * ·)) := by
    apply disjoint_left.mpr
    intro x hx hix
    obtain ⟨d,-,rfl⟩ := mem_image.mp hix
    exact h.pp.coprime_iff_not_dvd.mp pco ((dvd_mul_right p d).trans (Nat.mem_divisors.mp hx).1)
  have qq : Disjoint (D ∪ D.image (p * ·)) (D.image (q * ·)) := by
    apply disjoint_left.mpr
    intro x hx hix
    obtain ⟨d,-,rfl⟩ := mem_image.mp hix
    apply h.qp.coprime_iff_not_dvd.mp qco
    rcases mem_union.mp hx with hd|hd
    · exact (dvd_mul_right q d).trans (Nat.mem_divisors.mp hd).1
    obtain ⟨a,ha,eq⟩ := mem_image.mp hd
    have dv : q ∣ p*a := ⟨d,eq⟩
    have ca := (Nat.coprime_primes h.qp h.pp).mpr h.pq.ne'
    exact (ca.dvd_of_dvd_mul_left dv).trans (Nat.mem_divisors.mp ha).1
  have tot : (∑ d ∈ D, d) = 2304 := by decide +kernel
  unfold total seed
  rw [sum_union qq,sum_union pp,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left p0 e),
    sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left q0 e),← mul_sum,← mul_sum,tot]
  ring

lemma seedGap (h : Pair p q) (ds : Dense (seed p q)) : Ready (seed p q) := by
  let D := (1155 : ℕ).divisors
  have init : (1155 : ℕ).properDivisors ⊆ D := by decide +kernel
  have pre : D ⊆ seed p q := fun _ hd => mem_union.mpr (.inl (mem_union.mpr (.inl hd)))
  refine ⟨Subset.trans init pre,ds,?_⟩
  intro S no
  by_contra bad
  have put (x : ℕ) (hx : x ∈ seed p q) (b : x ≤ total S + 6) : x ∈ S :=
    Classical.byContradiction fun xno => bad ⟨x,hx,xno,b⟩
  have st : D ⊆ S := by
    by_contra miss
    obtain ⟨x,hx,xn,le⟩ := gapFull S miss
    exact xn (put x (pre hx) le)
  have base : total D = 2304 := by decide +kernel
  have pL := h.lo
  have qL := h.pq
  have pU := h.pmax
  have qU := h.qmax
  have c (x : ℕ) (xp : x.Prime) (xl : 1145 ≤ x) (m : ℕ) : x*m ∉ D := by
    intro hx
    exact xp.coprime_iff_not_dvd.mp (cop x xp xl)
      ((dvd_mul_right _ _).trans (Nat.mem_divisors.mp hx).1)
  have act (T : Finset ℕ) (x : ℕ) (ts : T ⊆ S) (out : x ∉ T)
      (xs : x ∈ seed p q) (xl : x ≤ total T + 6) :
      insert x T ⊆ S ∧ total (insert x T) = x+total T :=
    ⟨insert_subset_iff.mpr ⟨put x xs (by have := monoSum ts;omega),ts⟩,sum_insert out⟩
  have addp (m : ℕ) (hm : m ∈ D) : p*m ∈ seed p q :=
    mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨m,hm,rfl⟩))))
  have addq (m : ℕ) (hm : m ∈ D) : q*m ∈ seed p q :=
    mem_union.mpr (.inr (mem_image.mpr ⟨m,hm,rfl⟩))
  have cp := c p h.pp pL
  have cq := c q h.qp (by omega)
  obtain ⟨s1,e1⟩ := act D (p*1) st (cp 1) (addp 1 (by decide)) (by omega)
  obtain ⟨s2,e2⟩ := act _ (q*1) s1 (by simp only [mem_insert, not_or];exact ⟨by omega,cq 1⟩)
      (addq 1 (by decide)) (by omega)
  obtain ⟨s3,e3⟩ := act _ (p*3) s2 (by simp only [mem_insert, not_or];exact ⟨by omega,by omega,cp 3⟩)
      (addp 3 (by decide)) (by omega)
  obtain ⟨s4,e4⟩ := act _ (q*3) s3 (by simp only [mem_insert, not_or];exact ⟨by omega,by omega,by omega,cq 3⟩)
      (addq 3 (by decide)) (by omega)
  have dif : p*5 ≠ q*3 := by
    intro e
    have d : p ∣ q*3 := ⟨5,e.symm⟩
    have c' := (Nat.coprime_primes h.pp h.qp).mpr qL.ne
    have := Nat.le_of_dvd (by decide : 0 < 3) (c'.dvd_of_dvd_mul_left d)
    omega
  obtain ⟨s5,e5⟩ := act _ (p*5) s4 (by simp only [mem_insert, not_or];exact ⟨by omega,by omega,by omega,by omega,cp 5⟩)
      (addp 5 (by decide)) (by omega)
  have sz := monoSum s5
  by_cases hi : total S+1+6800 ≤ total (seed p q)
  · obtain ⟨x,hx,nx,xl⟩ := shiftHit (Subset.trans init st)
      (ds (total S + 1) (by omega) hi)
    exact nx (put x hx (by omega))
  rw [seedDef h] at hi
  apply no
  intro x hx
  apply put x hx
  rcases mem_union.mp hx with hy|hy
  · rcases mem_union.mp hy with a|a
    · have := Nat.le_of_dvd (by decide : 0 < 1155) (Nat.mem_divisors.mp a).1
      omega
    obtain ⟨d,hd,rfl⟩ := mem_image.mp a
    have := Nat.mul_le_mul_left p (Nat.le_of_dvd (by decide : 0 < 1155) (Nat.mem_divisors.mp hd).1)
    omega
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
  have := Nat.mul_le_mul_left q (Nat.le_of_dvd (by decide : 0 < 1155) (Nat.mem_divisors.mp hd).1)
  omega
end Dense1155.Layers

open Finset
namespace Dense1155.Layers

lemma pairBase {p q : ℕ} (h : Pair p q) (cert : SeedCertificate) :
    Ready (1155*(p*q)).properDivisors := by
  obtain ⟨bound,ds⟩ := cert p q h
  have pc := h.pp
  have qc := h.qp
  have pp := pc.pos
  have qp := qc.pos
  have co := cop p pc h.lo
  have cq := cop q qc (h.lo.trans h.pq.le)
  have np : ¬ p ∣ 1155 := pc.coprime_iff_not_dvd.mp co
  have nq : ¬ q ∣ 1155 := qc.coprime_iff_not_dvd.mp cq
  have pg (r : ℕ) (dr : r ∣ p*q) (lt : r < p*q)
      (d : ℕ) (hd : d ∈ (1155 : ℕ).divisors) : r*d ∈ (1155*(p*q)).properDivisors := by
    obtain ⟨dv,-⟩ := Nat.mem_divisors.mp hd
    have le := Nat.le_of_dvd (by decide : 0 < 1155) dv
    rw [mul_comm r d]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dv dr, by nlinarith⟩
  have sub : seed p q ⊆ (1155*(p*q)).properDivisors := by
    intro x hx
    rcases mem_union.mp hx with h'|h'
    · rcases mem_union.mp h' with a|a
      · have b : 1 < p*q := by nlinarith [pc.one_lt,qc.one_lt]
        simpa using pg 1 (one_dvd _) b x a
      obtain ⟨d,hd,rfl⟩ := mem_image.mp a
      exact pg p (dvd_mul_right _ _) (by nlinarith [qc.one_lt]) d hd
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h'
    exact pg q (dvd_mul_left _ _) (by nlinarith [pc.one_lt]) d hd
  apply Grows.apply (A := seed p q) _ (seedGap h ds)
  refine ⟨sub,?_⟩
  intro S inc no
  let T := (1155 : ℕ).properDivisors.filter (fun d => (p*q)*d ∈ S)
  have notall : ¬ (1155 : ℕ).properDivisors ⊆ T := by
    intro all
    apply no
    intro x hx
    obtain ⟨dx,xlt⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨d,r,dv,dr,rfl⟩ := Nat.dvd_mul.mp dx
    have d1155 := Nat.mem_divisors.mpr ⟨dv,show (1155 : ℕ) ≠ 0 by decide⟩
    obtain ⟨i,j,di,dj,rfl⟩ := Nat.dvd_mul.mp dr
    rcases (Nat.dvd_prime pc).mp di with rfl|rfl <;>
      rcases (Nat.dvd_prime qc).mp dj with rfl|rfl
    · apply inc
      simpa using (show d ∈ seed p q from mem_union.mpr (.inl (mem_union.mpr (.inl d1155))))
    · rw [one_mul,mul_comm]
      exact inc (mem_union.mpr (.inr (mem_image.mpr ⟨d,d1155,rfl⟩)))
    · rw [mul_one,mul_comm]
      exact inc (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨d,d1155,rfl⟩)))))
    rw [mul_comm]
    exact (mem_filter.mp (all (Nat.mem_properDivisors.mpr
      ⟨dv,Nat.lt_of_mul_lt_mul_right xlt⟩))).2
  have dis (d : ℕ) (_ : d ∈ T) : p*q*d ∉ seed p q := by
    intro hx
    rcases mem_union.mp hx with hv|hv
    · rcases mem_union.mp hv with a|a
      · exact np ((dvd_mul_of_dvd_left (dvd_mul_right p q) d).trans (Nat.mem_divisors.mp a).1)
      obtain ⟨z,hz,e⟩ := mem_image.mp a
      rw [mul_assoc] at e
      exact nq ((show q ∣ z from ⟨d,Nat.eq_of_mul_eq_mul_left pp e⟩).trans (Nat.mem_divisors.mp hz).1)
    obtain ⟨z,hz,e⟩ := mem_image.mp hv
    rw [mul_comm p q,mul_assoc] at e
    exact np ((show p ∣ z from ⟨d,Nat.eq_of_mul_eq_mul_left qp e⟩).trans (Nat.mem_divisors.mp hz).1)
  have le := scaled (by positivity : 0 < p*q) (S:=S) (T:=T)
    (fun _ ht => (mem_filter.mp ht).2) _ inc dis
  obtain ⟨d,hd,dm,dl⟩ := gap1155 T notall
  have kl := Nat.mul_le_mul_left (p*q) dl
  rw [mul_add,mul_two] at kl
  rw [seedDef h] at le
  rw [mul_assoc 2 p] at bound
  refine ⟨p*q*d,?_,fun mem => dm (mem_filter.mpr ⟨hd,mem⟩),by omega⟩
  obtain ⟨hd',lt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm _ d]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hd' _,
    Nat.mul_lt_mul_of_pos_right lt (by positivity)⟩
end Dense1155.Layers

open Finset
namespace Dense1155.Layers
def Extends (b A c : ℕ) : Prop :=
  ∀ T : Finset ℕ, ¬ b.properDivisors ⊆ T →
    ∃ d ∈ b.properDivisors, d ∉ T ∧
      (c*d + 13599 ≤ part A + c * total T ∨
      (A + 13599 ≤ part A + c * total T ∧ c*d + 13599 ≤ part A + A + c * total T))

lemma layer {b q k : ℕ} (hb : 1 < b) (hq : q.Prime) (hc : q.Coprime b)
    (bl : b ≤ 2 * part b) (lower : 13599 ≤ part (b*q^k))
    (h : Extends b (b*q^k) (q^(k+1))) (g : Ready (b*q^k).properDivisors) :
    Ready (b*q^(k+1)).properDivisors := by
  apply Grows.apply (A := (b*q^k).properDivisors) _ g
  let A := b*q^k
  let c := q^(k+1)
  have q0 := hq.pos
  have A0 : 0 < A := by unfold A; positivity
  have c0 : 0 < c := by unfold c; positivity
  have mul : b*q^(k+1) = A*q := by rw [pow_succ, ← mul_assoc]
  have old : A ∈ (b*q^(k+1)).properDivisors :=
    Nat.mem_properDivisors.mpr (mul.symm ▸
      ⟨dvd_mul_right _ _, by nlinarith [hq.one_lt]⟩ : A ∣ b*q^(k+1) ∧ A < b*q^(k+1))
  refine ⟨Dense105.Layers.nested (Nat.mem_properDivisors.mp old).1 (by positivity), ?_⟩
  intro S hs hn
  change A.properDivisors ⊆ S at hs
  have new (d : ℕ) (hd : d ∈ b.properDivisors) : c*d ∈ (b*q^(k+1)).properDivisors := by
    obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm b]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ h1, Nat.mul_lt_mul_of_pos_left h2 c0⟩
  have notdvd (d : ℕ) : ¬ c*d ∣ A := by
    intro h
    have t : q^k*q ∣ q^k*b := by
      rw [← pow_succ,mul_comm _ b]
      exact (dvd_mul_right c d).trans h
    exact hq.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mul_dvd_mul_left (by positivity) t)
  let T := b.properDivisors.filter (fun d => c*d ∈ S)
  have sel (d : ℕ) (hd : d ∈ T) : c*d ∈ S := (mem_filter.mp hd).2
  have dis (d : ℕ) (_ : d ∈ T) : c*d ∉ A.properDivisors :=
    fun hd => notdvd d (Nat.mem_properDivisors.mp hd).1
  have basic : part A + c*total T ≤ total S := scaled c0 sel _ hs dis
  by_cases aa : A ∉ S ∧ A+13599 ≤ total S
  · exact ⟨A,old,aa⟩
  change 13599 ≤ part A at lower
  have missing : ¬ b.properDivisors ⊆ T := by
    intro cover
    have A_in : A ∈ S := by
      by_contra no
      have h : part b ≤ total T := monoSum cover
      have b2 : b ≤ 2 * total T := by omega
      have m2 : A ≤ c*total T := by
        have u := Nat.mul_le_mul_left (q^k) b2
        have w := Nat.mul_le_mul_right (q^k * total T) hq.two_le
        unfold c A
        rw [pow_succ',mul_comm b]
        nlinarith
      exact aa ⟨no,by omega⟩
    apply hn
    intro x hx
    obtain ⟨⟨z,e⟩,lt⟩ := Nat.mem_properDivisors.mp hx
    by_cases dv : q ∣ z
    · obtain ⟨w,rfl⟩ := dv
      rw [mul,mul_comm q w,← mul_assoc] at e
      have ez := Nat.eq_of_mul_eq_mul_right hq.pos e
      have xd : x ∣ A := ⟨w,ez⟩
      rcases (Nat.le_of_dvd A0 xd).eq_or_lt with eq|le
      · rwa [eq]
      exact hs (Nat.mem_properDivisors.mpr ⟨xd,le⟩)
    have hz : z ∣ b := (hq.coprime_iff_not_dvd.mpr dv).symm.pow_right (k+1)
      |>.dvd_of_dvd_mul_right (show z ∣ b*q^(k+1) from ⟨x,e.trans (mul_comm x z)⟩)
    obtain ⟨d,ed⟩ := hz
    have zp : 0 < z := Nat.pos_of_dvd_of_pos (show z ∣ b from ⟨d,ed⟩) (by omega)
    have xd : x = c*d := by
      apply Nat.eq_of_mul_eq_mul_right zp
      rw [← e,ed]
      unfold c
      ring
    rw [xd] at lt ⊢
    rw [mul_comm b] at lt
    exact sel d (cover (Nat.mem_properDivisors.mpr
      ⟨⟨z,ed.trans (mul_comm z d)⟩,Nat.lt_of_mul_lt_mul_left lt⟩))
  obtain ⟨d,hd,dm,le⟩ := h _ missing
  refine ⟨c*d,new d hd,fun hx => dm (mem_filter.mpr ⟨hd,hx⟩),?_⟩
  rcases le with l|⟨f,l⟩
  · exact l.trans basic
  have x : A ∈ S := Classical.byContradiction fun n => aa ⟨n,f.trans basic⟩
  have add : insert A A.properDivisors ⊆ S := insert_subset_iff.mpr ⟨x,hs⟩
  have disc (d : ℕ) (h : d ∈ T) : c*d ∉ insert A A.properDivisors := by
    intro h'
    rcases mem_insert.mp h' with he|he
    · exact notdvd d (dvd_of_eq he)
    exact dis d h he
  have h := scaled c0 sel _ add disc
  have miss : A ∉ A.properDivisors := fun ha => (Nat.mem_properDivisors.mp ha).2.false
  have eq : total (insert A A.properDivisors) = A+part A := sum_insert miss
  rw [eq] at h
  exact l.trans (by rw [add_comm (part A) A];exact h)
end Dense1155.Layers

open Finset
namespace Dense1155.Layers

lemma firstGap {p j : ℕ} (pp : p.Prime) :
    Gap (1155*p^j).divisors (6*p^j) := by
  intro T miss
  have p0 := pp.pos
  obtain ⟨d,hd,dn⟩ := not_subset.mp miss
  obtain ⟨a,b,ad,bd,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
  obtain ⟨e,ej,rfl⟩ := (Nat.dvd_prime_pow pp).mp bd
  have missing : ¬ ∀ x ∈ (1155 : ℕ).divisors, p^e*x ∈ T := by
    intro all
    apply dn
    rw [mul_comm]
    exact all a (Nat.mem_divisors.mpr ⟨ad,by decide⟩)
  obtain ⟨x,hx,xn,xl⟩ := scaleGap (by positivity : 0 < p^e) gapFull missing
  have le := Nat.pow_le_pow_right p0 ej
  refine ⟨p^e*x,Nat.mem_divisors.mpr ⟨?_,by positivity⟩,xn,by omega⟩
  rw [mul_comm]
  exact Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1 (pow_dvd_pow p ej)

lemma lowerLayer {p j : ℕ} (pp : p.Prime) :
    (1155*p^j).divisors ⊆ (1155*p^(j+1)).properDivisors := by
  intro d hd
  have p0 := pp.pos
  have pos : 0 < 1155*p^j := by positivity
  have dv := (Nat.mem_divisors.mp hd).1
  rw [pow_succ,← mul_assoc]
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,
    (Nat.le_of_dvd pos dv).trans_lt (by nlinarith [pp.one_lt])⟩

lemma lastGap {p j : ℕ} (pp : p.Prime) (cp : p.Coprime 1155)
    (T : Finset ℕ) (mis : ¬ (1155*p^(j+1)).properDivisors ⊆ T)
    (inc : (1155*p^j).divisors ⊆ T) :
    ∃ d ∈ (1155*p^(j+1)).properDivisors, d ∉ T ∧
      d + 2304*p^j ≤ total T + 2*p^(j+1) := by
  have p0 := pp.pos
  let R := (1155 : ℕ).properDivisors.filter (fun d => p^(j+1)*d ∈ T)
  have no : ¬ (1155 : ℕ).properDivisors ⊆ R := by
    intro ok
    apply mis
    intro x hx
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨a,b,ad,bd,rfl⟩ := Nat.dvd_mul.mp dv
    obtain ⟨e,ej,rfl⟩ := (Nat.dvd_prime_pow pp).mp bd
    rcases ej.eq_or_lt with eq|le
    · rw [eq] at lt ⊢
      rw [mul_comm]
      exact (mem_filter.mp (ok (Nat.mem_properDivisors.mpr
        ⟨ad,Nat.lt_of_mul_lt_mul_right lt⟩))).2
    exact inc (Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul ad (pow_dvd_pow p (by omega)),by positivity⟩)
  have dis (d : ℕ) (_ : d ∈ R) : p^(j+1)*d ∉ (1155*p^j).divisors := by
    intro hx
    have f := (dvd_mul_right (p^(j+1)) d).trans (Nat.mem_divisors.mp hx).1
    rw [pow_succ,mul_comm 1155] at f
    exact pp.coprime_iff_not_dvd.mp cp (Nat.dvd_of_mul_dvd_mul_left (by positivity) f)
  have sz := scaled (T:=R) (by positivity : 0 < p^(j+1))
    (fun _ hx => (mem_filter.mp hx).2) _ inc dis
  have sig := s1155 (cp.pow_left j).symm
  change full (1155*p^j) + _ ≤ _ at sz
  rw [sig,eqn] at sz
  obtain ⟨d,hd,dm,dl⟩ := gap1155 R no
  have t := Nat.mul_le_mul_left (p^(j+1)) dl
  rw [mul_add,mul_two] at t
  refine ⟨p^(j+1)*d,?_,fun h => dm (mem_filter.mpr ⟨hd,h⟩),by omega⟩
  obtain ⟨ad,lt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm _ d]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right ad _,
    Nat.mul_lt_mul_of_pos_right lt (by positivity : 0 < p^(j+1))⟩

lemma expand {p q j k : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pc : p.Coprime 1155) (qc : q.Coprime 1155)
    (pl : 1145 ≤ p) (pu : p ≤ 2320) (ql : 1145 ≤ q) (qu : q ≤ 2320)
    (cap : 2*p*q + 13600 ≤ 2304*(1+p+q)) :
    Extends (1155*p^(j+1)) (1155*p^(j+1)*q^k) (q^(k+1)) := by
  intro T miss
  let A := 1155*p^(j+1)*q^k
  let u := p^j*q^k
  let c := q^(k+1)
  have p0 := pp.pos
  have q0 := qp.pos
  have u0 : 0 < u := by unfold u;positivity
  have u1 : 1 ≤ u := u0
  have c0 : 0 < c := by unfold c;positivity
  have a : A = 1155*(p*u) := by unfold A u; rw [pow_succ'];ring
  have copm : Nat.Coprime 1155 (p*u) :=
    pc.symm.mul_right ((pc.pow_left j).symm.mul_right (qc.pow_left k).symm)
  have excessCap : 1149*p*u ≤ part A := by rw [a,mul_assoc];exact ample copm
  have scale : c*p^j = q*u := by unfold c u; rw [pow_succ']; ring
  by_cases cover : (1155*p^j).divisors ⊆ T
  · obtain ⟨d,hd,dm,dl⟩ := lastGap pp pc T miss cover
    have lower : 2304*p^j ≤ total T := by
      have sub : full (1155*p^j) ≤ total T := monoSum cover
      rw [s1155 (pc.pow_left j).symm,eqn] at sub
      omega
    have uL : u ∈ (p*u).properDivisors := Nat.mem_properDivisors.mpr
      ⟨dvd_mul_left _ _,by nlinarith⟩
    have uh : u ≤ part (p*u) := by
      simpa [total,part] using monoSum (singleton_subset_iff.mpr uL)
    have big : 2304*((1+p)*u) ≤ part A + A := by
      rw [← eqn,a,s1155 copm,eqn,add_mul,one_mul]
      omega
    have low : 2304*q*u ≤ c*total T := by
      rw [mul_assoc,← scale]
      exact le_trans (le_of_eq (by ring : 2304*(c*p^j)=c*(2304*p^j))) (Nat.mul_le_mul_left _ lower)
    have fit : A + 13599 ≤ part A + c * total T := by
      rw [a] at excessCap ⊢
      have l : 6*p + 13599 ≤ 2304*q := by omega
      have eq := Nat.mul_le_mul_right u l
      linarith only [eq,low,excessCap,u1]
    refine ⟨d,hd,dm,.inr ⟨fit,?_⟩⟩
    have sum : c*d+2304*q*u ≤ c*total T + (2*p*q)*u := by
      have same : 2*p*q*u = c*(2*p^(j+1)) := by unfold c u; rw [pow_succ',pow_succ']; ring
      rw [same,mul_assoc 2304,← scale]
      linarith only [Nat.mul_le_mul_left c dl]
    change c*d+13599 ≤ part A+A+c*total T
    linarith only [sum,big,Nat.mul_le_mul_right u cap,u1]
  obtain ⟨d,hd,dm,dl⟩ := firstGap pp T cover
  refine ⟨d,lowerLayer pp hd,dm,.inl ?_⟩
  have step : c*d ≤ c*total T+6*q*u := by
    rw [mul_assoc 6,← scale]
    linarith only [Nat.mul_le_mul_left c dl]
  have lt : 6*q + 13599 ≤ 1149*p := by omega
  change c*d+13599 ≤ part A+c*total T
  linarith only [step,Nat.mul_le_mul_right u lt,u1,excessCap]

lemma timesPower {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p ≠ q) (pl : 1145 ≤ p) (pu : p ≤ 2320) (ql : 1145 ≤ q) (qu : q ≤ 2320)
    (cap : 2*p*q + 13600 ≤ 2304*(1+p+q)) (j k : ℕ)
    (start : Ready (1155*p^(j+1)*q).properDivisors) :
    Ready (1155*p^(j+1)*q^(k+1)).properDivisors := by
  have pc := cop p pp pl
  have qc := cop q qp ql
  have cpo := (pc.pow_left (j+1)).symm
  have small := ample cpo
  have p0 := pp.pos
  have q0 := qp.pos
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have gu : 1145 ≤ p^(j+1) := pl.trans (by simpa using Nat.pow_le_pow_right p0 (by omega : 1 ≤ j+1))
    refine layer (by omega) qp (qc.mul_right (((Nat.coprime_primes pp qp).mpr ne).symm.pow_right _))
      (by omega) ?_ (expand pp qp pc qc pl pu ql qu cap) ih
    rw [mul_assoc 1155]
    have h := ample (cpo.mul_right (qc.pow_left (k+1)).symm)
    have hi := Nat.le_mul_of_pos_right (p^(j+1)) (by positivity : 0 < q^(k+1))
    omega

lemma pairPowers {p q a b : ℕ} (h : Pair p q) (a1 : 1 ≤ a) (b1 : 1 ≤ b)
    (cert : SeedCertificate) :
    Ready (1155*(p^a*q^b)).properDivisors := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have pl := h.lo
  have ql := h.lo.trans h.pq.le
  have pu := h.pq.le.trans h.qmax
  have qu := h.qmax
  have cap := (cert p q h).1
  have base : Ready (1155*q^(0+1)*p).properDivisors := by
    rw [pow_one,mul_assoc,mul_comm q]
    exact pairBase h cert
  have flip : 2*q*p + 13600 ≤ 2304*(1+q+p) := by
    rw [mul_right_comm,add_right_comm]
    exact cap
  have one := timesPower h.qp h.pp h.pq.ne' ql qu pl pu flip 0 a base
  rw [pow_one,mul_right_comm] at one
  rw [← mul_assoc]
  exact timesPower h.pp h.qp h.pq.ne pl pu ql qu cap a b one
end Dense1155.Layers

open Finset
namespace Dense1155.Layers

lemma largeStep {u r : ℕ} (rp : r.Prime) (hl : 1300000 ≤ u)
    (hb : r ≤ 379*u) (hu : Nat.Coprime 1155 u)
    (hr : Nat.Coprime 1155 r) (hg : Gap (1155*u).properDivisors 6) (k : ℕ) :
    Extends (1155*u) (1155*u*r^k) (r^(k+1)) := by
  let A := 1155*u*r^k
  let c := r^(k+1)
  let w := u*r^k
  have r0 := rp.pos
  have wL : 1300000 ≤ w := hl.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have ca : c ≤ 379*w := by
    unfold c w
    rw [pow_succ',← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have eq : A = 1155*w := by unfold A w;ring
  have am : 1149*w ≤ part A := by rw [eq];exact ample (hu.mul_right (hr.pow_right k))
  intro T miss
  by_cases one : 1 ∈ T
  · have le : 1 ≤ total T := by simpa [total] using monoSum (singleton_subset_iff.mpr one)
    have amount := Nat.mul_le_mul_left c le
    obtain ⟨d,hd,dm,dl⟩ := hg T miss
    refine ⟨d,hd,dm,?_⟩
    change c*d+13599 ≤ part A+c*total T ∨
      (A+13599 ≤ part A+c*total T ∧ c*d+13599 ≤ part A+A+c*total T)
    have t := Nat.mul_le_mul_left c dl
    rw [mul_add] at t
    omega
  refine ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩,one,.inl ?_⟩
  change c*1+13599 ≤ part A+c*total T
  omega

lemma largePower {u r : ℕ} (rp : r.Prime) (hl : 1300000 ≤ u)
    (hb : r ≤ 379*u) (hu : Nat.Coprime 1155 u)
    (hr : r.Coprime (1155*u)) (hg : Ready (1155*u).properDivisors) (k : ℕ) :
    Ready (1155*(u*r^k)).properDivisors := by
  rw [← mul_assoc]
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have hc : Nat.Coprime 1155 r := hr.symm.of_dvd_left (dvd_mul_right _ _)
    have am := ample hu
    refine layer (by omega) rp hr (by omega) ?_ (largeStep rp hl hb hu hc hg.gap k) ih
    rw [mul_assoc 1155]
    have := ample (hu.mul_right (hc.pow_right k))
    have r0 := rp.pos
    have le := Nat.le_mul_of_pos_right u (by positivity : 0 < r^k)
    omega

lemma lastFactor {m u v : ℕ} (h : Inputs m) (eq : m=u*v) (hl : 1300000 ≤ u)
    (one : 1 < v) (big : 379*u < v.minFac) : v.Prime := by
  have pp := Nat.minFac_prime (show v ≠ 1 by omega)
  obtain ⟨w,ew⟩ := Nat.minFac_dvd v
  by_cases h1 : w = 1
  · have e : v = v.minFac := by simpa [h1] using ew
    exact e.symm ▸ pp
  have wp := Nat.pos_of_mul_pos_left (show 0 < v.minFac*w by omega)
  have mn := Nat.minFac_prime h1
  have dv := (Nat.minFac_dvd w).trans (show w ∣ v from ew.symm ▸ dvd_mul_left _ _)
  have le := (Nat.minFac_le_of_dvd mn.two_le dv).trans (Nat.le_of_dvd wp (Nat.minFac_dvd w))
  have lb : 492700000 ≤ v.minFac := by omega
  have huge : 10^21 ≤ 1155*m := by
    rw [eq,ew]
    exact le_trans (by decide : 10^21 ≤ 1155*(1300000*(492700000*492700000)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (Nat.mul_le_mul lb (lb.trans le))))
  exact False.elim ((not_le_of_gt h.cap) huge)

lemma finalHit {m u v : ℕ} (h : Inputs m) (eq : m=u*v)
    (hl : 1300000 ≤ u) (one : 1 < v) (big : 379*u < v.minFac)
    (lo : 6800 ≤ excess m) (hg : Ready (1155*u).properDivisors)
    (cu : Nat.Coprime 1155 u) (cv : v.Coprime (1155*u)) :
    Hit (1155*m).properDivisors (excess m) := by
  have pp := lastFactor h eq hl one big
  have same : 1155*m = 1155*u*v := by rw [eq,mul_assoc]
  have dv : 1155*u ∣ 1155*m := ⟨v,same⟩
  have pr : 1155*u ∈ (1155*m).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dv,by rw [same];nlinarith⟩
  have df : part (1155*u) < 1155*u := h.primitive _ pr
  have sg := s1155 cu
  have se := eqn (1155*u)
  have d : full (1155*u)+6 ≤ 2310*u := by omega
  have pv : full v = v+1 := pp.sum_divisors
  have vf : full (1155*m) = full (1155*u)*(v+1) := by
    rw [same,← pv]
    exact cv.symm.sum_divisors_mul
  have le := Nat.le_of_dvd (by omega : 0 < v) (Nat.minFac_dvd v)
  have fullB : full (1155*m) ≤ 2310*m + 36*u := by
    rw [vf,eq]
    linarith only [Nat.mul_le_mul_right (v+1) d,le,big]
  have hi : excess m + 6800 ≤ part (1155*u) := by
    rw [eqn] at fullB
    have am := ample cu
    unfold excess
    omega
  have m1 := h.many
  exact (hg.dense _ (by omega) hi).mono (Dense105.Layers.nested dv (by omega))
end Dense1155.Layers

open Finset
namespace Dense1155.Layers

lemma remaining {m : ℕ} (h : Inputs m) (lo : 6800 ≤ excess m)
    (v u : ℕ) (v0 : 0 < v) (hu : 1300000 ≤ u) (eq : m = u*v)
    (hg : Ready (1155*u).properDivisors)
    (coprime : (1155*u).Coprime v) :
    Hit (1155*m).properDivisors (excess m) := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases one : v = 1
    · rw [one,mul_one] at eq
      rw [← eq] at hg
      have a : 1155*m < part (1155*m) := h.abundant
      have ml : 1300000 ≤ m := by omega
      have hi : excess m+6800 ≤ part (1155*m) := by
        unfold excess
        omega
      exact hg.dense _ (by omega) hi
    obtain ⟨r,k,w,rf,rp,k1,w0,ew,nw,-⟩ := extractBlock (show 1 < v by omega)
    have rm : r ∣ v := rf.symm ▸ (Nat.minFac_dvd v)
    have cm : Nat.Coprime 1155 m := co1155 (by have := h.least;omega)
    have cu := cm.of_dvd_right (show u ∣ m from ⟨v,eq⟩)
    by_cases high : 379*u < r
    · exact finalHit h eq hu (by omega) (by omega) lo hg cu coprime.symm
    have rc := (coprime.of_dvd_right rm).symm
    have pk : 1 < r^k :=
      lt_of_lt_of_le rp.one_lt (by simpa using Nat.pow_le_pow_right rp.pos k1)
    have wv : w < v := by rw [ew];nlinarith
    have ul := hu.trans (Nat.le_mul_of_pos_right u (show 0 < r^k by omega))
    have cw := coprime.of_dvd_right (show w ∣ v from ⟨r^k,ew.trans (mul_comm _ w)⟩)
    refine ih w wv (u*r^k) w0 ul ?_ (largePower rp hu (by omega) cu rc hg k) ?_
    · rw [eq,ew,mul_assoc]
    rw [← mul_assoc]
    exact cw.mul_left ((rp.coprime_iff_not_dvd.mpr nw).pow_left k)

lemma finish : Finish := by
  intro ext cert small m h
  by_cases short : excess m < 6800
  · exact small m h short
  obtain ⟨p,q,a,b,v,pair,a1,b1,v0,eq,more⟩ := ext m h
  have p0 := pair.pp.pos
  have q0 := pair.qp.pos
  have pl := pair.lo.trans (show p ≤ p^a by simpa using Nat.pow_le_pow_right p0 a1)
  have ql := (pair.lo.trans pair.pq.le).trans
    (show q ≤ q^b by simpa using Nat.pow_le_pow_right q0 b1)
  have large : 1300000 ≤ p^a*q^b :=
    le_trans (by decide : 1300000 ≤ 1145*1145) (Nat.mul_le_mul pl ql)
  apply remaining h (by omega) v _ v0 large eq (pairPowers pair a1 b1 cert)
  have pv : p.Coprime v := pair.pp.coprime_iff_not_dvd.mpr
    (fun d => (not_lt_of_ge pair.pq.le) (more p pair.pp d))
  have qv : q.Coprime v := pair.qp.coprime_iff_not_dvd.mpr
    (fun d => (lt_irrefl q) (more q pair.qp d))
  have dv : v ∣ m := ⟨p^a*q^b,eq.trans (mul_comm _ _)⟩
  have cv := (co1155 (show 107 ≤ m.minFac by have := h.least;omega)).of_dvd_right dv
  exact cv.mul_left ((pv.pow_left a).mul_left (qv.pow_left b))
end Dense1155.Layers

open Finset
namespace Dense1155
lemma cover1155 (r : ℕ) (hi : r ≤ 1149) (a : r ≠ 2) (b : r ≠ 1147) :
    ∃ u ⊆ (1155 : ℕ).properDivisors, total u = r := by
  have w : total (1155 : ℕ).properDivisors = 1149 := by decide +kernel
  have one : 1 ∈ (1155 : ℕ).properDivisors := Nat.mem_properDivisors.mpr (by decide)
  by_cases e : r = 0
  · exact ⟨∅,empty_subset _,by simp [e,total]⟩
  by_cases f : r = 1
  · exact ⟨{1},singleton_subset_iff.mpr one,by simp [f,total]⟩
  by_cases g : r = 1149
  · exact ⟨_,Subset.refl _,w.trans g.symm⟩
  by_cases i : r = 1148
  · have s := sum_sdiff (f:=fun x => x) (singleton_subset_iff.mpr one)
    refine ⟨_ \ {1},sdiff_subset,?_⟩
    rw [sum_singleton] at s
    unfold total at *
    omega
  exact Dense105.ready_1155.reach r (by omega) (by change _ ≤ total _;omega)

theorem special (seedProof : SeedCertificate) (smallProof : SmallCertificate) :
    Dense105.Special := by
  intro m many least cap odd _ ab prim lo
  have dat : Inputs m := ⟨many,cap,(Nat.odd_mul.mp odd).2,ab,prim,least,lo⟩
  obtain ⟨s,ss,r,e,hi,a,b⟩ := Layers.finish extracted seedProof smallProof m dat
  obtain ⟨u,us,ue⟩ := cover1155 r hi a b
  have incl := Dense105.Layers.nested (dvd_mul_right 1155 m) ab.pos
  have small : s ⊆ (1155*m).properDivisors := ss.trans sdiff_subset
  have dis : Disjoint s u := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (ss x)).2 (us y)
  have sub := union_subset small (us.trans incl)
  refine ⟨ab.pos,(1155*m).properDivisors \ (s ∪ u),sdiff_subset,?_⟩
  have h := sum_sdiff (f:=fun x => x) sub
  rw [sum_union dis] at h
  unfold excess part total at e
  unfold total at ue
  unfold Nat.Abundant at ab
  omega
end Dense1155

open Finset
namespace Dense105
abbrev sigmaD (a : ℕ) := weight a.divisors

lemma extractBlock {v : ℕ} (hv : 1 < v) :
    ∃ p a w : ℕ, p = v.minFac ∧ p.Prime ∧ 1 ≤ a ∧ 0 < w ∧ v = p^a*w ∧
        ¬ p ∣ w ∧ (∀ r : ℕ, r.Prime → r ∣ w → p < r) := by
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ v := Nat.minFac_dvd v
  obtain ⟨a,w,hw,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v ≠ 0 by omega) p pp.ne_one
  refine ⟨p,a,w,rfl,pp,?_,?_,he,hw,?_⟩
  · by_contra! h
    have ha : a = 0 := by omega
    simp [ha] at he
    exact hw (he ▸ pd)
  · rw [he] at hv
    exact Nat.pos_of_mul_pos_left (by omega : 0 < p^a*w)
  · intro r hr hd
    have dd : r ∣ v := by rw [he]; exact dvd_mul_of_dvd_right hd _
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le dd) (by
      exact fun e => hw (e.symm ▸ hd))

lemma eulerLayer {p q a w : ℕ} (hp : p.Prime) (hw : ¬ p ∣ w)
    (hq : 2 ≤ q) (hl : q ≤ p) :
    (q-1) * sigmaD (p^a*w) ≤ q * p^a * sigmaD w := by
  have cp := (hp.coprime_iff_not_dvd.mpr hw).pow_left a
  have g : (p-1) * sigmaD (p^a) + 1 = p * p^a := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow hp, mul_comm, mul_comm p, ← pow_succ]
    have h := geom_sum_mul_add (p-1) (a+1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact h
  have h : (q-1) * sigmaD (p^a) ≤ q * p^a := by
    apply le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    have m : (q-1)*p ≤ (p-1)*q := by
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,mul_comm q]
      omega
    calc
      _ = (q-1)*((p-1)*sigmaD (p^a)) := by ring
      _ ≤ (q-1)*(p*p^a) := Nat.mul_le_mul_left _ (by omega)
      _ = (q-1)*p*p^a := by ring
      _ ≤ (p-1)*q*p^a := Nat.mul_le_mul_right _ m
      _ = _ := by ring
  have e : sigmaD (p^a*w) = sigmaD (p^a) * sigmaD w := cp.sum_divisors_mul
  rw [e, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

lemma tailRatio (k q v : ℕ) (hq : 2 ≤ q) (hv : 0 < v)
    (hl : ∀ p : ℕ, p.Prime → p ∣ v → q ≤ p) (hs : v < q^(k+1)) :
    (q-1)^k * sigmaD v ≤ q^k * v := by
  induction k generalizing v with
  | zero =>
    by_cases e : v = 1
    · simp [e,sigmaD,weight]
    have h := hl _ (Nat.minFac_prime e) (Nat.minFac_dvd v)
    have b := Nat.le_of_dvd hv (Nat.minFac_dvd v)
    rw [pow_one] at hs
    omega
  | succ k ih =>
    by_cases h : v = 1
    · simpa [h,sigmaD,weight] using Nat.pow_le_pow_left (Nat.sub_le q 1) (k+1)
    obtain ⟨p,a,w,ep,pp,ha,hw,he,hn,hm⟩ := extractBlock (show 1 < v by omega)
    have u := hl _ pp (ep.symm ▸ Nat.minFac_dvd v : p ∣ v)
    have pa : q ≤ p^a := u.trans (Nat.le_self_pow (by omega) _)
    have ws : w < q^(k+1) := by
      by_contra! z
      rw [he,pow_succ q (k+1),mul_comm (q^(k+1))] at hs
      exact hs.not_ge (Nat.mul_le_mul pa z)
    have b := ih w hw (fun r hr d => u.trans (hm r hr d).le) ws
    rw [he,pow_succ,pow_succ]
    calc
      _ = (q-1)^k*((q-1)*sigmaD (p^a*w)) := by ring
      _ ≤ (q-1)^k*(q*p^a*sigmaD w) := Nat.mul_le_mul_left _ (eulerLayer pp hn hq u)
      _ = q*p^a*((q-1)^k*sigmaD w) := by ring
      _ ≤ q*p^a*(q^k*w) := Nat.mul_le_mul_left _ b
      _ = _ := by ring


def Thin (l b x y : ℕ) : Prop := ∀ v : ℕ, 0 < v → b*v < 10^21 →
    (∀ r : ℕ, r.Prime → r ∣ v → l ≤ r) → x * sigmaD v ≤ y * v

lemma Thin.last {l b x y k : ℕ} (hl : 2 ≤ l)
    (bound : 10^21 ≤ b*l^(k+1)) (ratio : x*l^k ≤ y*(l-1)^k) : Thin l b x y := by
  intro v hv hb hvp
  have t : v < l^(k+1) := lt_of_mul_lt_mul_left (hb.trans_le bound) (Nat.zero_le b)
  have u := tailRatio k l v hl hv hvp t
  apply le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < l-1) k)
  calc
    _ = x*((l-1)^k*sigmaD v) := by ring
    _ ≤ x*(l^k*v) := Nat.mul_le_mul_left _ u
    _ = x*l^k*v := by ring
    _ ≤ y*(l-1)^k*v := Nat.mul_le_mul_right _ ratio
    _ = _ := by ring

lemma thinLeft {l b x y p a w : ℕ} (hp : p.Prime) (lp : l ≤ p)
    (lo : 2 ≤ l) (ha : 1 ≤ a) (_hw : 0 < w) (nw : ¬ p ∣ w)
    (bound : b*(p^a*w) < 10^21)
    (tail : b*l*w < 10^21 → (x*l)*sigmaD w ≤ (y*(l-1))*w) :
    x*sigmaD (p^a*w) ≤ y*(p^a*w) := by
  have h : b*l*w < 10^21 := by
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (lp.trans (Nat.le_self_pow (by omega) p)))) bound
  have t := tail h
  apply le_of_mul_le_mul_left _ (by omega : 0 < l-1)
  calc
    _ = x*((l-1)*sigmaD (p^a*w)) := by ring
    _ ≤ x*(l*p^a*sigmaD w) := Nat.mul_le_mul_left _ (eulerLayer hp nw lo lp)
    _ = (x*l*sigmaD w)*p^a := by ring
    _ ≤ (y*(l-1)*w)*p^a := Nat.mul_le_mul_right _ t
    _ = _ := by ring

lemma Thin.step {l l' b x y : ℕ} (hl : 2 ≤ l)
    (h : ∀ r : ℕ, l < r → r.Prime → l' ≤ r)
    (hx : x ≤ y) (s : Thin l' (b*l) (x*l) (y*(l-1))) : Thin l b x y := by
  intro v hv hb hvp
  by_cases e : v = 1
  · simpa [e,sigmaD,weight] using hx
  obtain ⟨p,a,w,_,pp,ha,hw,he,hn,hm⟩ := extractBlock (show 1 < v by omega)
  have hlp : l ≤ p := hvp _ pp (by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  rw [he] at hb ⊢
  exact thinLeft pp hlp hl ha hw hn hb (fun c => s w hw c
    (fun r pr rd => h _ (lt_of_le_of_lt hlp (hm r pr rd)) pr))

lemma primeCap : Thin 97 105 192 210 := by
  apply Thin.step (l':=101) (by decide) _ (by decide)
  · apply Thin.step (l':=102) (by decide) (by intros; omega) (by decide)
    exact Thin.last (k:=7) (by decide) (by decide) (by decide)
  · intro r hr hp
    by_contra! b
    interval_cases r <;> exact absurd hp (by norm_num)

lemma pairCap : Thin 109 (105*71) (192*71) (210*(71-1)) :=
  Thin.last (k:=8) (by decide) (by decide) (by decide)

lemma pairCap73 : Thin 97 (105*73) (192*73) (210*(73-1)) := by
  refine Thin.step (l':=101) (by decide) ?_ (by decide) ?_
  · intro r hr hp
    by_contra! b
    interval_cases r <;> exact absurd hp (by norm_num)
  refine Thin.step (l':=103) (by decide) ?_ (by decide) ?_
  · intro r hr hp
    by_contra! b
    interval_cases r <;> exact absurd hp (by norm_num)
  refine Thin.step (l':=107) (by decide) ?_ (by decide) ?_
  · intro r hr hp
    by_contra! b
    interval_cases r <;> exact absurd hp (by norm_num)
  refine Thin.step (l':=109) (by decide) ?_ (by decide) ?_
  · intro r hr hp
    by_contra! b
    interval_cases r <;> exact absurd hp (by norm_num)
  refine Thin.step (l':=113) (by decide) ?_ (by decide) ?_
  · intro r hr hp
    by_contra! b
    interval_cases r <;> exact absurd hp (by norm_num)
  exact Thin.last (k:=3) (by decide) (by decide) (by decide)

lemma primes105 {m : ℕ} (hm : 1 < m)
    (cap : 105*m < 10^21) (big : 210*m < 192*sigmaD m)
    (low : 5 ≤ m.minFac) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ m ∧
      (p ≤ 67 ∨ (71 ≤ p ∧ p ≤ 89 ∧
        ∃ q : ℕ, q.Prime ∧ p < q ∧ p*q ∣ m ∧ q ≤ 107 ∧ (p = 73 → q < 97))) := by
  obtain ⟨p,a,w,ep,pp,ha,hw,he,hn,hr⟩ := extractBlock hm
  have lo : 5 ≤ p := ep.symm ▸ low
  have pd : p ∣ m := ep.symm ▸ Nat.minFac_dvd m
  have pc : p ≤ 89 := by
    by_contra! x
    have t : 97 ≤ p := by
      by_contra! z
      interval_cases p <;> exact absurd pp (by norm_num)
    exact big.not_ge (primeCap m (by omega) cap (Nat.le_minFac.mp (Or.inr (ep ▸ t))))
  refine ⟨p,pp,lo,pd,?_⟩
  by_cases e : p ≤ 67
  · exact Or.inl e
  have pl : 71 ≤ p := by
    by_contra! z
    interval_cases p <;> exact absurd pp (by norm_num)
  rw [he] at big cap
  have wne : w ≠ 1 := by
    intro t
    apply big.not_ge
    apply thinLeft pp pl (by decide) ha hw hn cap
    intro _
    rw [t]
    have one : sigmaD 1 = 1 := by simp [sigmaD,weight]
    rw [one]
    decide
  have qq := Nat.minFac_prime wne
  have qd := Nat.minFac_dvd w
  have pq := hr _ qq qd
  have wt : w.minFac ≤ 107 := by
    by_contra! b
    have l : 109 ≤ w.minFac := by
      by_contra! u
      have f : w.minFac = 108 := by omega
      rw [f] at qq
      exact absurd qq (by norm_num)
    exact big.not_ge (thinLeft pp pl (by decide) ha hw hn cap
      (fun c => pairCap w hw c (Nat.le_minFac.mp (Or.inr l))))
  refine Or.inr ⟨pl,pc,w.minFac,qq,pq,?_,wt,?_⟩
  · rw [he]
    exact Nat.mul_dvd_mul (dvd_pow_self p (by omega)) qd
  · intro g
    by_contra! qlo
    exact big.not_ge (thinLeft pp (show 73 ≤ p by omega) (by decide) ha hw hn cap
      (fun c => pairCap73 w hw c (Nat.le_minFac.mp (Or.inr qlo))))

end Dense105

open Finset
namespace Dense105

lemma sigmaSub (x y : ℕ) : sigmaD (x*y) ≤ sigmaD x * sigmaD y := by
  let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  have h : (x*y).divisors ⊆ (x.divisors ×ˢ y.divisors).image f := by
    intro z hz
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hz
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,?_⟩,
      Nat.mem_divisors.mpr ⟨hb,?_⟩⟩, he⟩
    · exact left_ne_zero_of_mul hn
    · exact right_ne_zero_of_mul hn
  refine le_trans (sum_le_sum_of_subset (f := fun k => k) h) ?_
  have aux (s : Finset (ℕ × ℕ)) : weight (s.image f) ≤ ∑ z ∈ s, f z := by
    induction s using Finset.induction_on with
    | empty => simp [weight]
    | @insert z s hz ih =>
      rw [image_insert, sum_insert hz]
      by_cases he : f z ∈ s.image f
      · rw [insert_eq_of_mem he]
        omega
      · unfold weight
        rw [sum_insert he]
        exact Nat.add_le_add_left ih _
  refine (aux _).trans ?_
  simp only [sigmaD, weight, sum_product, f, sum_mul, mul_sum]
  exact le_of_eq sum_comm


lemma sigmaJoin (n : ℕ) : sigmaD n = weight n.properDivisors + n :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

lemma sigma105 {m : ℕ} (h : (105*m).Abundant) : 210*m < 192*sigmaD m := by
  have x := sigmaSub 105 m
  have e : sigmaD 105 = 192 := by decide +kernel
  rw [e] at x
  have eq := sigmaJoin (105*m)
  change 105*m < weight (105*m).properDivisors at h
  omega

lemma sevenExtract {m : ℕ} (hm : 1 < m) (mi : m.minFac = 7)
    (cap : 105*m < 10^21) (ab : (105*m).Abundant) :
    ∃ q : ℕ, q.Prime ∧ 11 ≤ q ∧ q ≤ 127 ∧ 735*q ∣ 105*m := by
  obtain ⟨p,a,w,ep,pp,ha,hw,he,hn,hr⟩ := extractBlock hm
  have e7 : p = 7 := ep.trans mi
  rw [e7] at he hn hr pp
  have X := sigmaSub 15 (7^(a+1)*w)
  have E : 105*m = 15 * (7^(a+1)*w) := by rw [he,pow_succ];ring
  have B : sigmaD 15 = 24 := by decide +kernel
  rw [← E,B] at X
  have L := eulerLayer (a:=a+1) pp hn (by decide : 2 ≤ 7) le_rfl
  have Z := sigmaJoin (105*m)
  change 105*m < weight (105*m).properDivisors at ab
  have abb : 30*w < 28*sigmaD w := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (7^(a+1)))
    have e : 105*m = 15*(7^(a+1)*w) := E
    rw [mul_left_comm, mul_left_comm (7^(a+1)) 28]
    rw [mul_assoc 7] at L
    omega
  have co : 735*w < 10^21 := by
    rw [E,← mul_assoc] at cap
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_trans (by decide : 735 ≤ 15*7^2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))) cap
  have t : Thin 128 735 28 30 := Thin.last (k:=8) (by decide) (by decide) (by decide)
  have wne : w ≠ 1 := by
    intro e
    apply abb.not_ge
    rw [e]
    exact (by decide : 28*sigmaD 1 ≤ 30*1)
  have h := Nat.minFac_prime wne
  have d := Nat.minFac_dvd w
  have ql := hr _ h d
  have low : 11 ≤ w.minFac := by
    by_contra! bad
    generalize w.minFac = q at h ql bad
    interval_cases q <;> exact absurd h (by norm_num)
  have hi : w.minFac ≤ 127 := by
    by_contra! bad
    exact abb.not_ge (t w hw co (Nat.le_minFac.mp (Or.inr bad)))
  refine ⟨_,h,low,hi,?_⟩
  rw [he,← mul_assoc]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 105 (dvd_pow_self 7 (by omega : a ≠ 0))) d
end Dense105

open Finset
namespace Dense105

def shelf : List ℕ := (List.range' 2 199).filter fun p => decide p.Prime

def inspectD (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
 | 0,_,_ => false
 | k+1,n,z => if n=1 then f z else
    match shelf.find? (fun p => n%p == 0) with
    | none => decide (n ≤ 40000) && f (z*(n+1))
    | some p =>
      let e := ((List.range' 1 15).find? fun a => n / p^a % p != 0).getD 0
      let w := p^e
      let t := n/w
      decide (w*t=n ∧ ¬ p ∣ t) && inspectD f k t (z*((w*p-1)/(p-1)))

def d_ok (u : ℕ) : Bool :=
  let m := 105*u
  decide (u%2=0 ∨ u%3=0 ∨ u=1 ∨ u=11 ∨ (2500 < u ∧ u%5≠0)) ||
    inspectD (fun s => decide (2*m ≤ s ∨ s + (if u ≤ 2500 then 22 else 6) ≤ 2*m)) 9 m 1

lemma shelfFactor {n : ℕ} (hn : 1 < n) (h : n ≤ 40000)
    (e : shelf.find? (fun p => n%p == 0) = none) : n.Prime := by
  by_contra b
  have z := Nat.minFac_sq_le_self (by omega : 0 < n) b
  have p := Nat.minFac_prime (show n ≠ 1 by omega)
  have y : n.minFac ≤ 200 := by nlinarith
  have m : n.minFac ∈ shelf := by
    apply List.mem_filter.mpr
    have := p.two_le
    exact ⟨List.mem_range'.mpr ⟨n.minFac-2,by omega,by omega⟩,decide_eq_true p⟩
  exact List.find?_eq_none.mp e n.minFac m (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))

lemma sigmaBlock {p : ℕ} (h : p.Prime) (e : ℕ) :
    sigmaD (p^e) = (p^e*p-1)/(p-1) := by
  have t := h.two_le
  have g : sigmaD (p^e)*(p-1)+1=p^e*p := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow h, ← pow_succ]
    have u := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel h.one_le] at u
    exact u
  exact (Nat.div_eq_of_eq_mul_left (by omega) (by omega)).symm

lemma inspectD_sound {n k z : ℕ} {f : ℕ → Bool} (hn : 0 < n)
    (ok : inspectD f k n z = true) : f (z*sigmaD n) = true := by
  induction k generalizing n z with
  | zero => simp [inspectD] at ok
  | succ k ih =>
    rw [inspectD] at ok
    split at ok
    · subst n
      simpa [sigmaD,weight] using ok
    rename_i he
    split at ok
    · rename_i no
      have ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      have p := shelfFactor (show 1 < n by omega) (of_decide_eq_true a) no
      rw [show sigmaD n = n+1 from p.sum_divisors]
      exact b
    · rename_i p ep
      have hp : p.Prime := of_decide_eq_true
        (List.mem_filter.mp (List.mem_of_find?_eq_some ep)).2
      let e := ((List.range' 1 15).find? fun a => n / p^a % p != 0).getD 0
      let t := n / p^e
      have h : p^e*t = n ∧ ¬ p ∣ t := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      have w := ih (n:=t) (z:=z*((p^e*p-1)/(p-1))) (Nat.pos_of_mul_pos_left
        (show 0 < p^e*t by rw [h.1];exact hn)) (Bool.and_eq_true_iff.mp ok).2
      have m : sigmaD n = sigmaD (p^e)*sigmaD t := by
        rw [← h.1]
        exact ((hp.coprime_iff_not_dvd.mpr h.2).pow_left e).sum_divisors_mul
      rw [m,sigmaBlock hp,← mul_assoc]
      exact w

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem pilotD : (List.range' 1 2500).all d_ok = true := by decide +kernel

def d_block (k : ℕ) : Bool :=
  (List.range' (250*k) 250).all (fun t => d_ok (10*t+5))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block0 : (List.range' 0 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block1 : (List.range' 4 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block2 : (List.range' 8 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block3 : (List.range' 12 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block4 : (List.range' 16 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block5 : (List.range' 20 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block6 : (List.range' 24 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block7 : (List.range' 28 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block8 : (List.range' 32 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block9 : (List.range' 36 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block10 : (List.range' 40 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block11 : (List.range' 44 4).all d_block = true := by decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
private theorem block12 : (List.range' 48 4).all d_block = true := by decide +kernel

theorem largeD {u : ℕ} (lo : 2500 < u) (hi : u < 130000) (hu : Odd u)
    (div : 5 ∣ u) : d_ok u = true := by
  have t : u = 10*(u/10)+5 := by
    obtain ⟨x,hx⟩ := hu
    omega
  have hh : (List.range' 0 52).all d_block = true := by
    change (List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 ++ List.range' 16 4 ++ List.range' 20 4 ++ List.range' 24 4 ++ List.range' 28 4 ++ List.range' 32 4 ++ List.range' 36 4 ++ List.range' 40 4 ++ List.range' 44 4 ++ List.range' 48 4).all d_block = true
    simp only [List.all_append, block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, Bool.true_and]
  have q : u/10/250 ∈ List.range' 0 52 := List.mem_range'.mpr ⟨u/10/250,by omega,by omega⟩
  have h := List.all_eq_true.mp hh _ q
  unfold d_block at h
  have e : u/10 ∈ List.range' (250*(u/10/250)) 250 :=
    List.mem_range'.mpr ⟨u/10%250,by omega,by omega⟩
  rw [t]
  exact List.all_eq_true.mp h _ e
end Dense105

open Finset
namespace Dense105

lemma cheapLimit {A v : ℕ} (ab : (A*v).Abundant) : (2*A)*v < sigmaD A*sigmaD v := by
  have h := sigmaJoin (A*v)
  change A*v < weight (A*v).properDivisors at ab
  have := sigmaSub A v
  rw [mul_assoc]
  omega

lemma thinApprox {l b x y k : ℕ} (hl : 2 ≤ l)
    (bound : 10^21 ≤ b*l^(k+1)) (ratio : x*l+y*k ≤ y*l) :
    Thin l b x y := by
  have h (n : ℕ) : l^(n+1) ≤ (l-1)^n * l + n * l^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have L := Nat.mul_le_mul_right l ih
      have w := Nat.mul_le_mul_right l (Nat.pow_le_pow_left (Nat.sub_le l 1) n)
      have T : (l-1)^n*l*l = (l-1)^n*(l-1)*l + (l-1)^n*l := by
        have e : l - 1 + 1 = l := by omega
        conv_lhs => arg 2; rw [← e]
        ring
      rw [pow_succ l (n+1),pow_succ (l-1) n]
      rw [add_mul,T] at L
      rw [pow_succ l n]
      nlinarith only [L,w,pow_succ l n]
  apply Thin.last (k:=k) hl bound
  apply le_of_mul_le_mul_right _ (by omega : 0 < l)
  have u := Nat.mul_le_mul_right (l^k) ratio
  have w := Nat.mul_le_mul_left y (h k)
  rw [pow_succ] at w
  nlinarith only [u,w]

lemma prefixLower {u : ℕ} (hu : 0 < u) : 192*u ≤ sigmaD (105*u) := by
  have h : ((105 : ℕ).divisors.image (· * u)) ⊆ (105*u).divisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hx).1 (dvd_refl _), by positivity⟩
  have s : sigmaD 105 = 192 := by decide +kernel
  have le := sum_le_sum_of_subset (f:=fun x => x) h
  rw [sum_image (by intro a ha b hb e;exact Nat.eq_of_mul_eq_mul_right hu e), ← sum_mul] at le
  rw [← s]
  exact le

lemma evenSigma {u : ℕ} (nd : ¬ 3 ∣ u) : 4 ∣ sigmaD (105*u) := by
  have c : Nat.Coprime 3 (35*u) := by
    exact Nat.Coprime.mul_right (by decide) ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr nd)
  have e : sigmaD (105*u) = sigmaD 3 * sigmaD (35*u) := by
    rw [show 105*u = 3*(35*u) by ring]
    exact c.sum_divisors_mul
  rw [e,show sigmaD 3 = 4 by decide]
  exact dvd_mul_right _ _

lemma sixSigma {u : ℕ} (nd : ¬ 5 ∣ u) : 6 ∣ sigmaD (105*u) := by
  have c : Nat.Coprime 5 (21*u) := by
    exact Nat.Coprime.mul_right (by decide) ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr nd)
  have e : sigmaD (105*u) = sigmaD 5 * sigmaD (21*u) := by
    rw [show 105*u = 5*(21*u) by ring]
    exact c.sum_divisors_mul
  rw [e,show sigmaD 5 = 6 by decide]
  exact dvd_mul_right _ _

lemma deficit {u : ℕ} (lo : 13 ≤ u) (hi : u < 130000) (odd : Odd u)
    (nd : ¬3 ∣ u) (defi : sigmaD (105*u) < 210*u) :
    sigmaD (105*u) + (if u≤2500 then 22 else 6) ≤ 210*u := by
  by_cases z : 2500 < u ∧ ¬5 ∣ u
  · have := sixSigma z.2
    rw [if_neg (not_le.mpr z.1)]
    omega
  have h : d_ok u = true := by
    by_cases l : u ≤ 2500
    · apply List.all_eq_true.mp pilotD
      rw [List.mem_range'_1]
      omega
    · exact largeD (by omega) hi odd (by omega)
  have H : ¬ (u%2=0 ∨ u%3=0 ∨ u=1 ∨ u=11 ∨ (2500 < u ∧ u%5≠0)) := by
    obtain ⟨v,hv⟩ := odd
    omega
  simp only [d_ok, H, decide_false, Bool.false_or] at h
  have J := inspectD_sound (by omega : 0 < 105*u) h
  simp only [one_mul,decide_eq_true_eq] at J
  omega

lemma primeBound {u r : ℕ} (lo : 13 ≤ u) (hi : u < 130000) (odd : Odd u)
    (nd : ¬3 ∣ u) (defi : sigmaD (105*u) < 210*u)
    (cap : 105*u*r < 10^21) (ab : (105*u*r).Abundant) (hr : 1 < r) :
    r.minFac + 245 ≤ 87*u := by
  by_contra bad
  let l := 87*u - 245
  have le : 2 ≤ l := by unfold l;omega
  have h := deficit lo hi odd nd defi
  have t : Thin l (105*u) (sigmaD (105*u)) (2*(105*u)) := by
    by_cases v : u ≤ 2500
    · apply thinApprox (k:=6) le
      · exact le_trans (by decide : 10^21 ≤ (105*13)*(87*13-245 : ℕ)^7)
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by unfold l;omega) _))
      rw [if_pos v] at h
      have m := Nat.mul_le_mul_right l h
      rw [add_mul] at m
      rw [show 2*(105*u) = 210*u by omega]
      unfold l at *
      omega
    · apply thinApprox (k:=2) le
      · exact le_trans (by decide : 10^21 ≤ (105*2500)*(87*2500-245 : ℕ)^3)
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by unfold l;omega) _))
      rw [if_neg v] at h
      have m := Nat.mul_le_mul_right l h
      rw [add_mul] at m
      rw [show 2*(105*u) = 210*u by omega]
      unfold l at *
      omega
  exact (cheapLimit ab).not_ge (t r (by omega) cap (Nat.le_minFac.mp (Or.inr (by unfold l;omega))))

lemma hugePrime {u r : ℕ} (lo : 130000 ≤ u) (odd : Odd u) (nd : ¬3 ∣ u)
    (defi : sigmaD (105*u) < 210*u) (cap : 105*u*r < 10^21)
    (hr : 1 < r) (bad : ¬r.minFac + 245 ≤ 87*u) : r.Prime ∧
    weight (105*u*r).properDivisors - 105*u*r + 123 ≤ weight (105*u).properDivisors := by
  have rp : r.Prime := by
    by_contra h
    have bd : 10^21 ≤ 105*u*r := by
      apply le_trans (by decide : 10^21 ≤ (105*130000)*(87*130000-245 : ℕ)^2)
      exact Nat.mul_le_mul (by omega) (le_trans (Nat.pow_le_pow_left (by omega : 87*130000-245 ≤ r.minFac) _) (Nat.minFac_sq_le_self (by omega) h))
    omega
  refine ⟨rp,?_⟩
  rw [rp.minFac_eq] at bad
  have d : sigmaD (105*u) + 2 ≤ 2*(105*u) := by
    have := evenSigma nd
    obtain ⟨x,hx⟩ := odd
    omega
  have h := Nat.mul_le_mul_right r d
  rw [add_mul, mul_assoc 2] at h
  have j := sigmaSub (105*u) r
  have er : sigmaD r = r+1 := by simpa [sigmaD,weight,add_comm] using rp.sum_divisors
  rw [er,mul_add,mul_one] at j
  have w := prefixLower (by omega : 0 < u)
  have e := sigmaJoin (105*u*r)
  have a := sigmaJoin (105*u)
  omega

lemma affordProof : Afford := by
  intro n A r cap odd _ nine ab prim lo dvd excl eq hr
  subst n
  obtain ⟨u,rfl⟩ := dvd
  have od : Odd u := (Nat.odd_mul.mp (Nat.odd_mul.mp odd).1).2
  have nd : ¬ 3 ∣ u := by
    rintro ⟨v,rfl⟩
    exact nine ⟨35*v*r, by ring⟩
  have defic : sigmaD (105*u) < 210*u := by
    have h := prim (105*u) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,by nlinarith⟩)
    change weight (105*u).properDivisors < 105*u at h
    have := sigmaJoin (105*u)
    omega
  have j := sigmaJoin (105*u)
  have w := prefixLower (by omega : 0 < u)
  unfold sigmaD at j w defic
  by_cases small : u < 13
  · have e : u = 5 ∨ u = 7 := by obtain ⟨x,hx⟩ := od;omega
    rcases e with rfl|rfl
    · have s : weight (105*5 : ℕ).divisors = 992 := by decide +kernel
      have l : r.minFac < 223 := by
        by_contra! k
        have t : Thin 223 525 992 1050 := Thin.last (k:=7) (by decide) (by decide) (by decide)
        have a := cheapLimit ab
        change 1050*r < weight (105*5 : ℕ).divisors*sigmaD r at a
        rw [s] at a
        exact a.not_ge (t r (by omega) cap (Nat.le_minFac.mp (Or.inr k)))
      left; omega
    · have s : weight (105*7 : ℕ).divisors = 1368 := by decide +kernel
      have l : r.minFac < 195 := by
        by_contra! k
        have t : Thin 195 735 1368 1470 := Thin.last (k:=7) (by decide) (by decide) (by decide)
        have a := cheapLimit ab
        change 1470*r < weight (105*7 : ℕ).divisors*sigmaD r at a
        rw [s] at a
        exact a.not_ge (t r (by omega) cap (Nat.le_minFac.mp (Or.inr k)))
      left; omega
  by_cases h : r.minFac + 245 ≤ 87*u
  · left
    by_cases y : u = 13
    · subst u
      have s : weight (105*13 : ℕ).divisors = 2688 := by decide +kernel
      omega
    obtain ⟨x,hx⟩ := od
    omega
  right
  by_cases b : u < 130000
  · exact (h (primeBound (by omega) b od nd defic cap ab hr)).elim
  exact hugePrime (by omega) od nd defic cap hr h
end Dense105

open Finset
namespace Dense1155
def firstMask : ℕ := ((2 ^ 1150 - 1) ^^^ 2 ^ 2) ^^^ 2 ^ 1147
def mask : List ℕ → ℕ
  | [] => firstMask
  | d :: l => let w := mask l; w ||| (w <<< d)
def trunc (w : ℕ) : ℕ := w &&& (2 ^ 6800 - 1)
def smallMask : List ℕ → ℕ
  | [] => firstMask
  | d :: l => let w := smallMask l; trunc (w ||| (w <<< d))

lemma above385 {v : ℕ} (hv : 385 < v) : v ∉ (1155 : ℕ).properDivisors := by
  have h1155 : (1155 : ℕ).properDivisors = {1,3,5,7,11,15,21,33,35,55,77,105,165,231,385} := by decide +kernel
  rw [h1155]
  simp only [mem_insert, mem_singleton]
  omega

private lemma bits_form {t u v : ℕ}
    (a : t ≠ 2) (b : t ≠ v)
    (h : ((((2 ^ u - 1 : ℕ) ^^^ 2 ^ 2) ^^^ 2 ^ v).testBit t) = true) :
    t < u := by
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
      Nat.testBit_two_pow, decide_eq_false (Ne.symm a), decide_eq_false (Ne.symm b)] at h
  simpa only [Bool.xor_false, decide_eq_true_eq] using h

private lemma from_first {t : ℕ} (h : firstMask.testBit t = true) :
    t ≤ 1149 ∧ t ≠ 2 ∧ t ≠ 1147 := by
  unfold firstMask at h
  by_cases a : t = 2
  · subst t; revert h; decide +kernel
  by_cases b : t = 1147
  · subst t; revert h; decide +kernel
  exact ⟨Nat.le_of_lt_succ (bits_form (u:=1150) a b h),a,b⟩

private lemma mask_subset {l : List ℕ} {E : ℕ} (hd : l.Nodup) (h : (mask l).testBit E = true) :
    ∃ s ⊆ l.toFinset, ∃ r : ℕ, total s + r = E ∧ r ≤ 1149 ∧ r ≠ 2 ∧ r ≠ 1147 := by
  induction l generalizing E with
  | nil =>
    exact ⟨∅, empty_subset _, E, by simp [total], from_first h⟩
  | cons d l ih =>
    rw [List.nodup_cons] at hd
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨he,h⟩
    · obtain ⟨s,hs,x,hx⟩ := ih hd.2 h
      exact ⟨s,hs.trans (subset_insert _ _),x,hx⟩
    · obtain ⟨s,hs,x,eq,hx⟩ := ih hd.2 h
      have ne : d ∉ s := fun hds => hd.1 (List.mem_toFinset.mp (hs hds))
      refine ⟨insert d s, insert_subset_insert d hs, x, ?_, hx⟩
      rw [total, sum_insert ne]
      unfold total at eq
      omega

theorem mask_hit {S : Finset ℕ} {l : List ℕ} {E : ℕ}
    (hd : l.Nodup) (hs : ∀ x ∈ l, x ∈ S ∧ 385 < x)
    (h : (mask l).testBit E = true) : Hit S E := by
  obtain ⟨s,hsub,r,hr⟩ := mask_subset hd h
  refine ⟨s,?_,r,hr⟩
  intro x hx
  have hx' := hs x (List.mem_toFinset.mp (hsub hx))
  exact mem_sdiff.mpr ⟨hx'.1,above385 hx'.2⟩

theorem smallMask_implies_mask {l : List ℕ} {E : ℕ}
    (h : (smallMask l).testBit E = true) : (mask l).testBit E = true := by
  induction l generalizing E with
  | nil => exact h
  | cons d l ih =>
    simp only [smallMask, trunc, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true]
    rcases h.1 with h | ⟨h₁,h₂⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨h₁,ih h₂⟩

theorem mask_small_hit {S : Finset ℕ} {l : List ℕ} {E : ℕ}
    (hd : l.Nodup) (hs : ∀ x ∈ l, x ∈ S ∧ 385 < x)
    (h : (smallMask l).testBit E = true) : Hit S E :=
  mask_hit hd hs (smallMask_implies_mask h)
end Dense1155
open Finset
namespace Dense1155

def seedP : List ℕ := [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913]
def seedAll : List ℕ := [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311]
def canPair (p q : ℕ) : Bool :=
  decide (p < q) && [1,2,3,4].any (fun k : ℕ =>
    decide (1155*p*q^k < 10^21 ∧ 385*(p-1)*(q-1)^k < 384*p*q^k))
def seedQ (p : ℕ) : List ℕ := seedAll.filter (canPair p)

private def seedListed (a : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].any
    (fun d => decide (1 < d ∧ d < a ∧ a%d=0)) ||
  decide (a ∈ seedAll ∧ (a ≤ 1930 → a ∈ seedP))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem seedListed_check :
    (List.range' 1145 1176).all seedListed = true := by decide +kernel

private lemma seedPrime {a : ℕ} (hp : a.Prime) (lo : 1145 ≤ a) (hi : a ≤ 2320) :
    a ∈ seedAll ∧ (a ≤ 1930 → a ∈ seedP) := by
  have h := List.all_eq_true.mp seedListed_check a (by exact List.mem_range'.mpr ⟨a-1145,by omega,by omega⟩)
  simp only [seedListed,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨d,_,hd,le,hm⟩|h
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm)
    omega
  · exact h

theorem pair_mem {p q : ℕ} (h : Pair p q) : p ∈ seedP ∧ q ∈ seedQ p := by
  have lt := h.pq
  have lo := h.lo
  have top := h.qmax
  refine ⟨(seedPrime h.pp lo (by omega)).2 h.pmax, List.mem_filter.mpr
    ⟨(seedPrime h.qp (by omega) top).1, ?_⟩⟩
  obtain ⟨k,hk,kk,b,t⟩ := h.ratio
  unfold canPair
  rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨lt,k,?_,decide_eq_true ⟨b,t⟩⟩
  simp only [List.mem_cons, List.not_mem_nil]
  omega

end Dense1155
namespace Dense1155

def coinsTiny (p : ℕ) : List ℕ := [p,3*p,5*p,7*p,11*p]

private theorem tinyEntry {p d : ℕ} (h : d ∈ coinsTiny p) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 11 ∧ b ∣ 1155 ∧ d = b*p := by
  simp only [coinsTiny,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,by decide,by decide,by decide, by simp⟩
  · exact ⟨3,by decide,by decide,by decide,rfl⟩
  · exact ⟨5,by decide,by decide,by decide,rfl⟩
  · exact ⟨7,by decide,by decide,by decide,rfl⟩
  · exact ⟨11,by decide,by decide,by decide,rfl⟩

private theorem tinyNodup {l : List ℕ} (hl : l.Nodup)
    (hd : ∀ p ∈ l, p.Prime ∧ 1145 ≤ p) : (l.flatMap coinsTiny ++ [1155]).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨np,nl⟩ := List.nodup_cons.mp hl
    obtain ⟨pp,lo⟩ := hd p List.mem_cons_self
    have hd' : ∀ q ∈ l, q.Prime ∧ 1145 ≤ q := fun q h => hd q (List.mem_cons_of_mem _ h)
    have hn : (coinsTiny p).Nodup := by
      simp [coinsTiny]; omega
    rw [List.flatMap_cons,List.append_assoc]
    refine hn.append (ih nl hd') (List.disjoint_left.mpr ?_)
    intro d hp hq
    obtain ⟨a,al,au,_,rfl⟩ := tinyEntry hp
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,bl,bu,_,he⟩ := tinyEntry h
      have hpq : p ∣ b*q := he ▸ dvd_mul_left p a
      rcases pp.dvd_mul.mp hpq with hab | hpq
      · exact Nat.not_dvd_of_pos_of_lt bl (by omega) hab
      · have hqp := (hd' q hq).1.dvd_iff_eq pp.ne_one |>.mp hpq
        exact np (hqp ▸ hq)
    · have e := List.mem_singleton.mp h
      have hp1155 : p ∣ 1155 := e ▸ dvd_mul_left p a
      rcases pp.dvd_mul.mp (show p ∣ 3*385 from hp1155) with h | h
      · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
      · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

theorem missTiny {m E : ℕ} (hm : Inputs m) (hn : ¬ Hit (1155*m).properDivisors E)
    (l : List ℕ) (hl : l.Nodup) (hd : ∀ p ∈ l, p.Prime ∧ 1145 ≤ p ∧ p ∣ m) :
    (smallMask (l.flatMap coinsTiny ++ [1155])).testBit E = false := by
  refine Bool.eq_false_iff.mpr (fun hit => hn (mask_small_hit
    (tinyNodup hl (fun p h => ⟨(hd p h).1,(hd p h).2.1⟩)) ?_ hit))
  intro x hx
  rw [Nat.mem_properDivisors]
  have big := hm.many
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,lo,dvd⟩ := hd p hp
    obtain ⟨b,bl,bu,dc,rfl⟩ := tinyEntry h
    have pm := Nat.le_of_dvd (by omega) dvd
    refine ⟨⟨Nat.mul_dvd_mul dc dvd,?_⟩,?_⟩
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show b < 1155 by omega) (by omega))
        (Nat.mul_le_mul_left _ pm)
    · exact lt_of_lt_of_le (show 385 < p by omega) (Nat.le_mul_of_pos_left _ bl)
  · have := List.mem_singleton.mp h
    subst x
    exact ⟨⟨dvd_mul_right _ _,by omega⟩,by decide⟩
end Dense1155
namespace Dense1155

def tinySeed (p q : ℕ) : List ℕ := [p,3*p,5*p,7*p,q,3*q,5*q,7*q,1155]
def windowMask (w : ℕ) : ℕ := (2 ^ w - 1) <<< 6800
def seedOk (p q : ℕ) : Bool :=
    let x := windowMask (2304 + 16*(p+q) + 1 - 13600)
    decide (2*p*q + 13600 ≤ 2304*(1+p+q)) && ((mask (tinySeed p q) &&& x) == x)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
theorem seedPairs_ok : seedP.all (fun p => (seedQ p).all (seedOk p)) = true := by decide +kernel

end Dense1155

open Finset
namespace Dense1155

def laterCoins (p q : ℕ) : List ℕ :=
  [1155*q,1155*p,385*q,385*p,231*q,231*p,165*q,165*p,105*q,105*p,77*q,77*p,55*q,55*p,35*q,35*p,33*q,33*p,21*q,21*p,15*q,15*p,11*q,11*p]
def allCoins (p q : ℕ) : List ℕ := laterCoins p q ++ tinySeed p q

def baseCoins (l : List ℕ) : Finset ℕ := (1155 : ℕ).properDivisors ∪ l.toFinset

private lemma coin_total {l : List ℕ} (hd : l.Nodup) (hb : ∀ x ∈ l, 385 < x) :
    total (baseCoins l) = 1149 + l.sum := by
  have dis : Disjoint (1155 : ℕ).properDivisors l.toFinset := by
    exact disjoint_left.mpr fun x hx h => above385 (hb x (List.mem_toFinset.mp h)) hx
  have hsum : total (1155 : ℕ).properDivisors = 1149 := by decide +kernel
  unfold total at hsum
  rw [total, baseCoins, sum_union dis, hsum, List.sum_toFinset (fun x => x) hd]
  simp

private lemma window_is_set {n a t : ℕ} (l : a ≤ t) (u : t - a < n) :
    (((2 ^ n - 1 : ℕ) <<< a).testBit t) = true := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true]
  exact ⟨decide_eq_true l,decide_eq_true u⟩

private lemma goodMask {p q t : ℕ} (h : seedOk p q = true) (lo : 6800 ≤ t)
    (hi : t + 6800 ≤ 2304 + 16*(p+q)) : (mask (tinySeed p q)).testBit t = true := by
  simp only [seedOk,Bool.and_eq_true,beq_iff_eq] at h
  have e := h.2
  have bits := congrArg (fun z : ℕ => z.testBit t) e
  have bit : (windowMask (2304 + 16*(p+q) + 1 - 13600)).testBit t = true := by
    exact window_is_set (n := 2304 + 16*(p+q) + 1 - 13600) lo (by omega)
  rw [Nat.testBit_and, bit, Bool.and_true] at bits
  exact bits

private lemma dense_seed_start {p q : ℕ} (h : seedOk p q = true)
    (hd : (tinySeed p q).Nodup) (hb : ∀ x ∈ tinySeed p q, 385 < x) :
    Dense (baseCoins (tinySeed p q)) := by
  intro t lo hi
  rw [coin_total hd hb] at hi
  have len : 1149 + (tinySeed p q).sum = 2304 + 16*(p+q) := by
    simp only [tinySeed, List.sum_cons, List.sum_nil]
    omega
  rw [len] at hi
  exact mask_hit hd (fun x hx =>
    ⟨mem_union.mpr (Or.inr (List.mem_toFinset.mpr hx)), hb x hx⟩) (goodMask h lo hi)

private def Fits (s : ℕ) : List ℕ → Prop
  | [] => True
  | d :: l => Fits s l ∧ d + 13599 ≤ s + l.sum

private lemma extend_coins {l a : List ℕ} (h : Dense (baseCoins a))
    (hd : (l ++ a).Nodup) (hb : ∀ x ∈ l ++ a, 385 < x)
    (hf : Fits (1149 + a.sum) l) : Dense (baseCoins (l ++ a)) := by
  induction l with
  | nil => simpa using h
  | cons d l ih =>
    rw [List.cons_append,List.nodup_cons] at hd
    rw [List.cons_append] at hb
    rw [Fits] at hf
    have out := above385 (hb d List.mem_cons_self)
    have tail : ∀ x ∈ l ++ a, 385 < x := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have ne : d ∉ baseCoins (l ++ a) := by
      simp only [baseCoins,mem_union,List.mem_toFinset]
      exact fun hn => hn.elim out hd.1
    have e : baseCoins (d :: l ++ a) = insert d (baseCoins (l ++ a)) := by
      rw [List.cons_append,baseCoins,baseCoins,List.toFinset_cons,union_insert]
    rw [e]
    apply (ih hd.2 tail hf.1).insert ne out
    rw [coin_total hd.2 tail,List.sum_append]
    omega

set_option maxHeartbeats 1200000 in
private lemma later_fits {p q : ℕ} (lo : 1145 ≤ p) (lt : p < q) (top : q ≤ 2320) :
    Fits (1149 + (tinySeed p q).sum) (laterCoins p q) := by
  simp only [tinySeed, laterCoins, Fits, List.sum_cons, List.sum_nil]
  repeat' first | apply And.intro | exact True.intro | omega

private lemma high_coins {p q : ℕ} (lo : 1145 ≤ p) (lt : p < q) :
    ∀ d ∈ allCoins p q, 385 < d := by
  simp only [allCoins,laterCoins,tinySeed,List.forall_mem_append,List.forall_mem_cons]
  repeat' first | apply And.intro | trivial | omega

set_option maxHeartbeats 2000000 in
private lemma seed_eq (p q : ℕ) : seed p q = baseCoins (allCoins p q) := by
  have f : (1155 : ℕ).divisors = {1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155} := by decide +kernel
  have g : (1155 : ℕ).properDivisors = {1,3,5,7,11,15,21,33,35,55,77,105,165,231,385} := by decide +kernel
  simp only [seed,baseCoins,allCoins,laterCoins,tinySeed,f,g,List.toFinset_append,
    List.toFinset_cons,List.toFinset_nil,image_insert,image_singleton,
    Nat.mul_comm p,Nat.mul_comm q]
  simp only [← singleton_union, union_empty]
  ac_rfl

private lemma seed_index {p : ℕ} (lo : 1145 ≤ p) (pp : p.Prime) :
    ¬ p ∣ 1155 := by
  intro h
  rcases pp.dvd_mul.mp (show p ∣ 3 * 385 from h) with h|h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma seed_count {p q : ℕ} (h : Pair p q) : (seed p q).card = 48 := by
  let D := (1155 : ℕ).divisors
  have card : D.card = 16 := by decide +kernel
  have pp := h.pp
  have qp := h.qp
  have lt := h.pq
  have lo := h.lo
  have dn : ∀ r : ℕ, 1145 ≤ r → r.Prime → Disjoint D (D.image (r*·)) := by
    intro r hr rp
    refine disjoint_left.mpr ?_
    intro x hx h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact seed_index hr rp (dvd_trans (dvd_mul_right _ _) (Nat.dvd_of_mem_divisors hx))
  have dpq : Disjoint (D.image (p*·)) (D.image (q*·)) := by
    refine disjoint_left.mpr ?_
    intro x hx hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,e⟩ := mem_image.mp hq
    rcases pp.dvd_mul.mp (show p ∣ q*b by rw [e]; exact dvd_mul_right p a) with dv|dv
    · exact ne_of_gt lt ((qp.dvd_iff_eq pp.ne_one).mp dv)
    · exact seed_index lo pp (dvd_trans dv (Nat.dvd_of_mem_divisors hb))
  have dp : (D.image (p*·)).card = 16 := by
    rw [card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left pp.pos e),card]
  have dq : (D.image (q*·)).card = 16 := by
    rw [card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left qp.pos e),card]
  change (D ∪ D.image (p*·) ∪ D.image (q*·)).card = _
  have hq := dn q (by omega) qp
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hq,dpq⟩),
      card_union_of_disjoint (dn p lo pp),card,dp,dq]

private lemma uniq_on_size (l : List ℕ) :
    l.toFinset.card ≤ l.length ∧ (l.length ≤ l.toFinset.card → l.Nodup) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.toFinset_cons, List.length_cons, List.nodup_cons]
    by_cases hx : x ∈ l
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr hx)]
      exact ⟨by omega, fun h => False.elim (by omega)⟩
    · rw [card_insert_of_notMem (fun h => hx (List.mem_toFinset.mp h))]
      exact ⟨by omega, fun h => ⟨hx, ih.2 (by omega)⟩⟩

private lemma nodup_all {p q : ℕ} (h : Pair p q) :
    (allCoins p q).Nodup := by
  have c := seed_count h
  rw [seed_eq,baseCoins] at c
  have hb := Finset.card_union_le (1155 : ℕ).properDivisors (allCoins p q).toFinset
  have cd : (1155 : ℕ).properDivisors.card = 15 := by decide +kernel
  have len : (allCoins p q).length = 33 := rfl
  apply (uniq_on_size _).2
  omega

theorem seedCertificate : SeedCertificate := by
  intro p q hp
  obtain ⟨h₁,h₂⟩ := pair_mem hp
  have ok := List.all_eq_true.mp (List.all_eq_true.mp seedPairs_ok p h₁) q h₂
  have hd := nodup_all hp
  have hb := high_coins hp.lo hp.pq
  have init := dense_seed_start ok (List.nodup_append.mp hd).2.1
    (fun d h => hb d (List.mem_append.mpr (Or.inr h)))
  refine ⟨?_, ?_⟩
  · simp only [seedOk,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1
  · rw [seed_eq]
    exact extend_coins init hd hb (later_fits hp.lo hp.pq hp.qmax)
end Dense1155

open Finset
namespace Dense1155
set_option maxRecDepth 12000 in
def smallPrimes : List ℕ := [1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191]

private def seedDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

private def smallKeep (a : ℕ) : Bool := seedDivisors.all (fun d => decide (a % d ≠ 0))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem verify_small_primes :
    (List.range' 1145 7047).filter smallKeep = smallPrimes := by decide +kernel

theorem small_prime_mem {r : ℕ} (hr : r.Prime) (lo : 1145 ≤ r) (hi : r ≤ 8191) :
    r ∈ smallPrimes := by
  rw [← verify_small_primes, List.mem_filter]
  refine ⟨List.mem_range'.mpr ⟨r-1145,by omega,by omega⟩, List.all_eq_true.mpr ?_⟩
  intro d hd
  have hb : seedDivisors.all (fun d => decide (1 < d ∧ d < 1145)) = true := by decide +kernel
  have hb' := of_decide_eq_true (List.all_eq_true.mp hb d hd)
  refine decide_eq_true ?_
  intro he
  exact (hr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero he)).elim (by omega) (by omega)
end Dense1155

namespace Dense1155

def smallTarget : ℕ := ((2 ^ (12*557) - 1) / (2^12 - 1)) <<< 126
def allSmall (w : ℕ) : Bool := (w &&& smallTarget) == smallTarget
def tinyPush (r t : ℕ) : ℕ := trunc (t ||| (t <<< r))
def addPrime (p w : ℕ) : ℕ :=
  tinyPush p (tinyPush (3*p) (tinyPush (5*p) (tinyPush (7*p) (tinyPush (11*p) w))))

def tinyPowers (u p : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (if 10^21 ≤ 1155*u*p^2 then [1] else [1,2,3,4,5,6,7]).all (fun a =>
    let z := p^a
    decide (10^21 ≤ 1155*u*z) || f z ((z*p-1)/(p-1)))

def propose (u s last k : ℕ) : ℕ :=
  let A := 385*u
  let D := A-384*s
  max (last+1) ((k*A+D-1)/D)

def chooseCut (u s last : ℕ) : ℕ × ℕ :=
  if 10^21 ≤ 1155*u*(last+1)^2 then (last+1, 1)
  else
    let k := ([2,3,4,5,6].find? (fun k => decide (10^21 ≤ 1155*u*(propose u s last k)^(k+1)))).getD 6
    (propose u s last k,k)

def tinyBound (u s L k : ℕ) : Bool :=
  decide (2 ≤ L ∧ L ≤ 8192 ∧ (1155*u*L^2 ≥ 10^21 ∨
    (1155*u*L^(k+1) ≥ 10^21 ∧ 385*u*(L-1)^k ≥ 384*s*L^k)))

def tinyWalk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,u,s,_,w =>
    if 385*u ≤ 384*s then decide (385*u+1134 ≤ 384*s) else terminal u s w
  | n+1,u,s,l,w =>
    if 385*u ≤ 384*s then decide (385*u+1134 ≤ 384*s)
    else if n = 0 ∧ clear u s 1134 = true then true else
      let bound := chooseCut u s l
      let L := bound.1
      tinyPrime (385*u) (384*s) w && tinyBound u s L bound.2 &&
        (decide (L ≤ l+1) || smallPrimes.all fun r =>
          decide (r ≤ l ∨ L ≤ r) ||
          let w' := addPrime r w
          allSmall w' || tinyPowers u r (fun z f => tinyWalk n (u*z) (s*f) r w'))

def tinyPair (p q : ℕ) : Bool :=
  let w := addPrime q (addPrime p (smallMask [1155]))
  allSmall w || tinyPowers q p (fun x a =>
    tinyPowers x q (fun y b => tinyWalk 2 (x*y) (a*b) q w))

def tinyRow (p : ℕ) : Bool := (seedQ p).all (tinyPair p)
end Dense1155

open Finset
namespace Dense1155

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem target_bits : (List.range' 21 1113).all (fun t =>
    decide (t%2=0) || smallTarget.testBit (6*t)) = true := by decide +kernel

private lemma miss_allSmall {m w : ℕ} (h : Tiny m) (rem : excess m % 12 = 6)
    (miss : w.testBit (excess m) = false) : allSmall w = false := by
  have a := h.large
  have b := h.small
  have h0 : excess m/6 ∈ List.range' 21 1113 := List.mem_range'.mpr
    ⟨excess m/6-21, by omega, by omega⟩
  have h1 := List.all_eq_true.mp target_bits _ h0
  rw [Bool.or_eq_true,decide_eq_true_eq,show 6*(excess m/6) = excess m by omega] at h1
  have h2 := h1.resolve_left (by omega)
  apply Bool.eq_false_iff.mpr
  intro he
  have eq := beq_iff_eq.mp he
  have hi := congrArg (fun w : ℕ => w.testBit (excess m)) eq
  simp only [Nat.testBit_and,miss,h2] at hi
  contradiction

private lemma tinyPowers_ok {u p a : ℕ} {f : ℕ → ℕ → Bool}
    (ok : tinyPowers u p f = true) (hu : 0 < u) (hp : p.Prime)
    (pl : 1145 ≤ p) (ha : 1 ≤ a) (bound : 1155*u*p^a < 10^21) :
    f (p^a) (full (p^a)) = true := by
  have ub : a < 8 := by
    by_contra! hh
    have h : 1155*1145^8 ≤ 1155*u*p^a :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hu)
        ((Nat.pow_le_pow_left pl 8).trans (Nat.pow_le_pow_right hp.pos hh))
    omega
  have g : ((p^a*p-1)/(p-1)) = full (p^a) := by
    apply Nat.div_eq_of_eq_mul_right (by omega)
    have hg : (p-1) * full (p^a) + 1 = p * p^a := by
      unfold full total
      rw [Nat.sum_divisors_prime_pow hp, mul_comm, mul_comm p, ← pow_succ]
      have h := geom_sum_mul_add (p-1) (a+1)
      rw [Nat.sub_add_cancel hp.one_le] at h
      exact h
    rw [mul_comm (p^a)]
    omega
  unfold tinyPowers at ok
  have listed : a ∈ (if 10^21 ≤ 1155*u*p^2 then [1] else [1,2,3,4,5,6,7]) := by
    split
    · have h2 : a < 2 := by
        by_contra! hh
        have h := Nat.mul_le_mul_left (1155*u) (Nat.pow_le_pow_right hp.pos hh)
        omega
      simp [show a = 1 by omega]
    · simp only [List.mem_cons,List.not_mem_nil]; omega
  have hv := List.all_eq_true.mp ok a listed
  exact (show f (p^a) ((p^a*p-1)/(p-1)) = true from
    (Bool.or_eq_true_iff.mp hv).resolve_left (fun h => bound.not_ge (of_decide_eq_true h))) |>
    fun r => g ▸ r

private def carried (xs : List ℕ) : ℕ :=
  smallMask (xs.flatMap coinsTiny ++ [1155])

private lemma carried_next (r : ℕ) (xs : List ℕ) :
    carried (r::xs) = addPrime r (carried xs) := by
  simp only [carried,List.flatMap_cons,coinsTiny,List.cons_append,List.nil_append,
    smallMask,tinyPush,addPrime]

private structure CutList (m l : ℕ) (xs : List ℕ) : Prop where
  low : 1145 ≤ l
  uniq : xs.Nodup
  valid : ∀ p ∈ xs, p.Prime ∧ 1145 ≤ p ∧ p ∣ m ∧ p ≤ l

private lemma CutList.push {m l : ℕ} {xs : List ℕ} (c : CutList m l xs)
    {r : ℕ} (pr : r.Prime) (dv : r ∣ m) (lt : l < r) : CutList m r (r::xs) := by
  have lo := c.low
  refine ⟨by omega,List.nodup_cons.mpr ⟨?_,c.uniq⟩,?_⟩
  · intro hr
    exact lt.not_ge (c.valid r hr).2.2.2
  · intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p; exact ⟨pr,by omega,dv,le_rfl⟩
    · obtain ⟨pa,pb,pc,pd⟩ := c.valid p h
      exact ⟨pa,pb,pc,pd.trans lt.le⟩

private lemma CutList.miss {m l : ℕ} {xs : List ℕ} (c : CutList m l xs)
    (h : Tiny m) (miss : ¬Hit (1155*m).properDivisors (excess m)) :
    (carried xs).testBit (excess m) = false := by
  refine missTiny h.toInputs miss xs c.uniq ?_
  intro p hp
  obtain ⟨a,b,d,_⟩ := c.valid p hp
  exact ⟨a,b,d⟩

private lemma Stage.tail_many {m u s l v} (h : Stage m u s l v)
    (de : 384*s < 385*u) : 1 < v := by
  have pos := h.pos
  by_contra! he
  have e := h.equation
  have o : full 1 = 1 := by simp [full,total]
  rw [show v = 1 by omega,o,mul_one,mul_one] at e
  omega

private lemma tinyWalk_sound (n : ℕ) {m : ℕ}
    (miss : ¬Hit (1155*m).properDivisors (excess m))
    {u s l v} (h : Stage m u s l v)
    {xs : List ℕ} (c : CutList m l xs)
    (ok : tinyWalk n u s l (carried xs) = true) : False := by
  induction n generalizing u s l v xs with
  | zero =>
    rw [tinyWalk] at ok
    split at ok
    · exact h.abundant_fail (of_decide_eq_true ok)
    · exact h.terminal_fail (by omega) (c.miss h.base miss) ok
  | succ n ih =>
    rw [tinyWalk] at ok
    split at ok
    · exact h.abundant_fail (of_decide_eq_true ok)
    have de : 384*s < 385*u := by omega
    split at ok
    · rename_i he
      have := h.base.small
      exact h.no_clear (by omega : excess m/6 ≤ 1134) he.2
    have hv := h.tail_many de
    let L := (chooseCut u s l).1
    let k := (chooseCut u s l).2
    obtain ⟨tim,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pr,cut⟩ := Bool.and_eq_true_iff.mp tim
    have hn := h.not_prime de (c.miss h.base miss) pr
    have hc : 2 ≤ L ∧ L ≤ 8192 ∧ (1155*u*L^2 ≥ 10^21 ∨
      (1155*u*L^(k+1) ≥ 10^21 ∧ 385*u*(L-1)^k ≥ 384*s*L^k)) := of_decide_eq_true cut
    have bound := h.cut hv hn hc.1 hc.2.2
    obtain ⟨r,a,w,er,rp,ha,hw,ew,_,rw'⟩ := extractBlock hv
    have dv : r ∣ v := er.symm ▸ Nat.minFac_dvd v
    have ll : l < r := h.rough r rp dv
    have rl : 1145 ≤ r := c.low.trans ll.le
    have ru : r < L := er.symm ▸ bound
    have rr : r ∈ smallPrimes := small_prime_mem rp rl (by omega)
    have dd : r ∣ m := h.prod.symm ▸ dvd_mul_of_dvd_right dv u
    have nw := c.push rp dd ll
    have miss' := nw.miss h.base miss
    rw [carried_next] at miss'
    have fail := miss_allSmall h.base h.rem miss'
    have lst := (Bool.or_eq_true_iff.mp rest).resolve_left (fun bad =>
      (show ¬L ≤ l+1 by omega) (of_decide_eq_true bad))
    have opt := List.all_eq_true.mp lst r rr
    have go := (Bool.or_eq_true_iff.mp opt).resolve_left (fun bad =>
      (show ¬(r ≤ l ∨ L ≤ r) by omega) (of_decide_eq_true bad))
    have oks := (Bool.or_eq_true_iff.mp go).resolve_left (fun bad => Bool.false_ne_true (fail.symm.trans bad))
    have next := h.next rp hw ew rw'
    have cap : 1155*u*r^a < 10^21 := by
      have z := h.base.cap
      rw [next.prod, ← mul_assoc, ← mul_assoc] at z
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) z
    have hu : 0 < u := by
      have he := h.prod
      have hm := h.base.many
      exact Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
    have done := tinyPowers_ok oks hu rp rl ha cap
    apply ih next nw
    rw [carried_next]
    exact done

theorem small_from_rows (ext : Extract)
    (rows : seedP.all tinyRow = true) : SmallCertificate := by
  intro m hu hsmall
  have h : Tiny m := ⟨hu,hsmall⟩
  obtain ⟨p,q,a,b,v,hpair,ha,hb,hv,hm,hvpr⟩ := ext m hu
  have stage := tiny_start h hv hm hpair hvpr
  obtain ⟨hp,hq⟩ := pair_mem hpair
  have ok : tinyPair p q = true :=
    List.all_eq_true.mp (List.all_eq_true.mp rows p hp) q hq
  have lowp := hpair.lo
  have pq := hpair.pq
  have lowq : 1145 ≤ q := by omega
  have pa : p ∣ m := hm.symm ▸
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a ≠ 0)) (q^b)) v
  have qb : q ∣ m := hm.symm ▸
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : b ≠ 0)) (p^a)) v
  have c : CutList m q [q,p] := by
    refine ⟨lowq,by simp [pq.ne'],?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨hpair.qp,lowq,qb,le_rfl⟩
    · exact ⟨hpair.pp,lowp,pa,pq.le⟩
  by_contra miss
  have msk := c.miss h miss
  rw [carried_next,carried_next] at msk
  have fail := miss_allSmall h stage.rem msk
  unfold tinyPair at ok
  have pk := (Bool.or_eq_true_iff.mp ok).resolve_left (fun bad => Bool.false_ne_true (fail.symm.trans bad))
  have qbound : 1155*p^a*q^b < 10^21 := by
    have z := h.cap
    rw [hm, ← mul_assoc, ← mul_assoc] at z
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hv) z
  have pbound : 1155*q*p^a < 10^21 := by
    rw [mul_right_comm]
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : b ≠ 0) q)) qbound
  have qk := tinyPowers_ok pk hpair.qp.pos hpair.pp lowp ha pbound
  have tree := tinyPowers_ok qk (pow_pos hpair.pp.pos a) hpair.qp lowq hb qbound
  apply tinyWalk_sound 2 miss stage c
  rw [carried_next,carried_next]
  exact tree

end Dense1155

/-
Tiny excesses 2 and 14 force divisibility by 525. For A equal to the prefix
and B half its divisor sum, every cofactor v satisfies Av+d = B σ(v), with
d = 1 or 7. The primitive hypothesis puts the next prime above B/(A-B)
when the tail is composite. An Euler ratio bound limits it from above.
When the window is wide we instead enumerate a short residue progression
and use the discriminant test for a product of two primes. Each proposed
cut and each multiplier is checked in Lean. Separate leaf lemmas keep
kernel evaluation local to individual subtrees.
-/

open Finset
namespace Dense105

structure TinyStage (A B l v d : ℕ) : Prop where
  ha : 0 < A
  hb : 0 < B
  hv : 0 < v
  hl : 3 ≤ l
  hd : d = 1 ∨ d = 7
  cap : A*v < 10^21
  eq : A*v + d = B * sigmaD v
  rough : ∀ p : ℕ, p.Prime → p ∣ v → l < p
  prim : ∀ t : ℕ, 0 < t → t ∣ v → t < v → B * sigmaD t < A*t

lemma TinyStage.next {A B l v d} (st : TinyStage A B l v d)
    {a p w : ℕ} (pp : p.Prime) (pl : l < p) (hw : 0 < w)
    (ve : v = p^a*w) (pw : ∀ r : ℕ, r.Prime → r ∣ w → p < r) :
    TinyStage (A*p^a) (B*sigmaD (p^a)) p w d := by
  have pos := st.ha
  have posb := st.hb
  have pp' := pp.pos
  have hs : 0 < sigmaD (p^a) := by
    unfold sigmaD weight
    rw [Nat.sum_divisors_prime_pow pp]
    exact sum_pos (fun x _ => by positivity) (nonempty_range_iff.mpr (by omega))
  have h := st.hl
  have cp : (p^a).Coprime w :=
    (pp.coprime_iff_not_dvd.mpr (fun e => (pw p pp e).false)).pow_left a
  refine ⟨by positivity,by positivity,hw,by omega,st.hd,?_,?_,pw,?_⟩
  · rw [mul_assoc,← ve]; exact st.cap
  · rw [mul_assoc,← ve,st.eq,ve,show sigmaD (p^a*w) = sigmaD (p^a)*sigmaD w from cp.sum_divisors_mul,mul_assoc]
  · intro t ht tv tw
    have access : p^a*t ∣ v := by rw [ve]; exact Nat.mul_dvd_mul_left _ tv
    have small : p^a*t < v := by rw [ve]; exact Nat.mul_lt_mul_of_pos_left tw (by positivity)
    have e := st.prim (p^a*t) (by positivity) access small
    have g : sigmaD (p^a*t) = sigmaD (p^a)*sigmaD t :=
      (cp.of_dvd_right tv).sum_divisors_mul
    rw [g, ← mul_assoc, ← mul_assoc] at e
    exact e

lemma TinyStage.prime_lower {A B l v d} (st : TinyStage A B l v d)
    (hv : 1 < v) (np : ¬v.Prime) : B/(A-B)+1 ≤ v.minFac := by
  let p := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pv := Nat.minFac_dvd v
  have pl : p < v := by
    refine lt_of_le_of_ne (Nat.le_of_dvd st.hv pv) ?_
    exact fun e => np (e ▸ pp)
  have e := st.prim p pp.pos pv pl
  have f : sigmaD p = p+1 := pp.sum_divisors
  rw [f,mul_add,mul_one] at e
  have s : B < A := by
    by_contra! hh
    have := Nat.mul_le_mul_right p hh
    omega
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < A-B)).mpr (by
    rw [mul_comm,Nat.sub_mul]
    change B < A*p-B*p
    omega)

lemma TinyStage.cap' {A B l v d} (st : TinyStage A B l v d) :
    v ≤ (10^21-1)/A := by
  refine (Nat.le_div_iff_mul_le st.ha).mpr ?_
  rw [mul_comm]
  have h := st.cap
  omega

lemma TinyStage.dvd {A B l v d} (st : TinyStage A B l v d) : Nat.gcd A B ∣ 7 := by
  have hd : Nat.gcd A B ∣ d := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) v)).mpr
    rw [st.eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  exact dvd_trans hd (by rcases st.hd with e|e <;> simp [e])
lemma TinyStage.cut {A B l v d L k : ℕ} (h : TinyStage A B l v d) (_hv : 1 < v) (hn : ¬v.Prime)
    (hl : 2 ≤ L) (hc : A*L^2 ≥ 10^21 ∨
      (A*L^(k+1) ≥ 10^21 ∧ A*(L-1)^k ≥ B*L^k)) : v.minFac < L := by
  by_contra! t
  have c := h.cap
  rcases hc with hx | ⟨hx,hy⟩
  · exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left t 2).trans
      (Nat.minFac_sq_le_self h.hv hn))))
  have vs : v < L^(k+1) := by
    by_contra! bad
    exact c.not_ge (hx.trans (Nat.mul_le_mul_left _ bad))
  have b := tailRatio k L v hl h.hv (Nat.le_minFac.mp (Or.inr t)) vs
  have e : A*v < B*sigmaD v := by
    have a := h.eq
    have f := h.hd
    omega
  have pos : 0 < (L-1)^k := pow_pos (by omega) _
  apply (Nat.mul_lt_mul_of_pos_right e pos).not_ge
  calc
    _ = B*((L-1)^k*sigmaD v) := by ring
    _ ≤ B*(L^k*v) := Nat.mul_le_mul_left _ b
    _ = B*L^k*v := by ring
    _ ≤ A*(L-1)^k*v := Nat.mul_le_mul_right _ hy
    _ = _ := by ring

end Dense105

open Finset
namespace Dense105

def powChain (A B p : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | k+1,y,t =>
      decide (10^21 ≤ A*y) ||
      (f (A*y) (B*t) && powChain A B p f k (y*p) (t*p+1))

def powRun (A B p : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  powChain A B p f 32 p (p+1)

private lemma powChain_ok {A B p a : ℕ} {f : ℕ → ℕ → Bool}
    (hp : p.Prime) (cap : A*p^a < 10^21) (k i : ℕ) (hi : i ≤ a)
    (ok : powChain A B p f k (p^i) (sigmaD (p^i)) = true) :
    f (A*p^a) (B*sigmaD (p^a)) = true := by
  induction k generalizing i with
  | zero => simp [powChain] at ok
  | succ k ih =>
    rw [powChain] at ok
    have ll : A*p^i < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hi)) cap
    have w := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp ok).resolve_left
      (fun e => ll.not_ge (of_decide_eq_true e)))
    rcases hi.eq_or_lt with e|e
    · subst i; exact w.1
    refine ih (i+1) e ?_
    have g : sigmaD (p^(i+1)) = sigmaD (p^i)*p+1 := by
      unfold sigmaD weight
      rw [Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, geom_sum_succ]
      ring
    rw [g, pow_succ]
    exact w.2

lemma powRun_ok {A B p a : ℕ} {f : ℕ → ℕ → Bool}
    (hp : p.Prime) (ha : 1 ≤ a) (cap : A*p^a < 10^21)
    (ok : powRun A B p f = true) : f (A*p^a) (B*sigmaD (p^a)) = true := by
  refine powChain_ok hp cap 32 1 ha ?_
  rw [pow_one,show sigmaD p = p+1 from hp.sum_divisors]
  exact ok
end Dense105

open Finset
namespace Dense105

def pqFail (v s : ℕ) : Bool :=
  let h := s-v-1
  decide (h^2 ≠ v ∧ (h^2 < 4*v ∨ Nat.sqrt (h^2-4*v) ^ 2 ≠ h^2 - 4*v))

private theorem primeSum105 {p : ℕ} (hp : p.Prime) :
    sigmaD p = 1+p := by
  unfold sigmaD weight
  simpa [Finset.sum_range_succ] using Nat.sum_divisors_prime_pow hp (k := 1) (f := fun x => x)

private theorem pairPass {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (le : p ≤ q) :
    pqFail (p*q) (sigmaD (p*q)) ≠ true := by
  unfold pqFail
  dsimp only
  rw [Ne, decide_eq_true_eq]
  by_cases e : p = q
  · subst q
    have sq : sigmaD (p*p) = 1 + p + p^2 := by
      unfold sigmaD weight
      rw [← pow_two, Nat.sum_divisors_prime_pow hp]
      simp [Finset.sum_range_succ]
    have z : sigmaD (p*p) - p*p - 1 = p := by rw [sq, pow_two]; omega
    rw [z, pow_two]
    simp
  · have cp := hp.coprime_iff_not_dvd.mpr (fun d => e ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
    have val : sigmaD (p*q) = sigmaD p * sigmaD q := cp.sum_divisors_mul
    have z : sigmaD (p*q) - p*q - 1 = p+q := by
      rw [val, primeSum105 hp, primeSum105 hq]
      ring_nf
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have sq : (p+(p+d))^2 = 4*(p*(p+d)) + d^2 := by ring
    rw [z,sq,Nat.add_sub_cancel_left]
    simp

theorem pq_bounded {v : ℕ} (hv : 1 < v) (np : ¬v.Prime)
    (f : pqFail v (sigmaD v) = true) : v.minFac^3 ≤ v := by
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,eq⟩ := Nat.minFac_dvd v
  change v = p*q at eq
  have hq : 1 < q := by
    rcases Nat.lt_or_ge q 2 with h|h
    · interval_cases q
      · simp at eq; omega
      · simp at eq; exact (np (eq.symm ▸ hp)).elim
    · omega
  have lp : p ≤ q := Nat.minFac_le_of_dvd hq (by rw [eq]; exact dvd_mul_left _ _)
  by_cases qp : q.Prime
  · rw [eq] at f
    exact (pairPass hp qp lp f).elim
  have rp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have lr : p ≤ q.minFac := Nat.minFac_le_of_dvd rp.two_le
    (dvd_trans (Nat.minFac_dvd q) (by rw [eq]; exact dvd_mul_left _ _))
  have rs : q.minFac^2 ≤ q := Nat.minFac_sq_le_self (by omega) qp
  change p^3 ≤ v
  calc
    p^3 = p * p^2 := by ring
    _ ≤ p*q := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left lr 2).trans rs)
    _ = v := eq.symm
end Dense105

namespace Dense105

private def backCoeff (A B : ℕ) : ℕ := ((-Nat.gcdA A B) % B).toNat

private def testResidue (A B V d g z : ℕ) : Bool :=
  (List.range (g*V/B+1)).all (fun k =>
    let t := (d*z)%B + B*k
    let v := t/g
    decide (t%g ≠ 0) || pqFail v ((A*v+d)/B))

def tinyWide (A B V : ℕ) : Bool :=
  let g := Nat.gcd A B
  let z := backCoeff A B
  decide (0 < g ∧ (A*z + g)%B = 0) && testResidue A B V 1 g z && testResidue A B V 7 g z

private lemma progressResidue {A B v d s g z : ℕ}
    (eg : (A*z + g)%B = 0) (eq : A*v+d = B*s) :
    (d*z)%B = g*v%B := by
  have h : A*z+g ≡ 0 [MOD B] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero eg)
  have h₁ := h.mul_right v
  rw [Nat.add_mul,zero_mul] at h₁
  have h₂ : A*v+d ≡ 0 [MOD B] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [eq]; exact dvd_mul_right _ _)
  have h₃ := h₂.mul_right z
  rw [Nat.add_mul,zero_mul,Nat.mul_right_comm A v z] at h₃
  exact Nat.ModEq.add_left_cancel' (A*z*v) (h₃.trans h₁.symm)

lemma tinyWide_false {A B V v d : ℕ} (_ha : 0 < A) (hb : 0 < B)
    (hd : d = 1 ∨ d = 7) (hv : 1 < v) (np : ¬v.Prime) (hi : v ≤ V)
    (cube : v < v.minFac^3) (eq : A*v+d = B*sigmaD v)
    (ok : tinyWide A B V = true) : False := by
  let g := Nat.gcd A B
  let z := backCoeff A B
  simp only [tinyWide,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hg : 0 < g := ok.1.1.1
  have allD : testResidue A B V d g z = true := by
    rcases hd with rfl|rfl
    · exact ok.1.2
    · exact ok.2
  have step := List.all_eq_true.mp allD (g*v/B) (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left g hi))))
  have e : (d*z)%B + B*(g*v/B) = g*v := by
    rw [progressResidue ok.1.1.2 eq,Nat.mod_add_div]
  simp only [e, Nat.mul_mod_right,Nat.mul_div_cancel_left _ hg,eq,Nat.mul_div_cancel_left _ hb,
    ne_eq,not_true_eq_false,decide_false,Bool.false_or] at step
  exact cube.not_ge (pq_bounded hv np step)

end Dense105

namespace Dense105

/-- Candidate chunks of width 192. Only coverage is used. -/
def roughChunk (j : ℕ) : List ℕ :=
  if j ≤ 31 then
    if j ≤ 15 then
      if j ≤ 7 then
        if j ≤ 3 then
          if j ≤ 1 then
            if j ≤ 0 then
              [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]
            else
              [193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383]
          else
            if j ≤ 2 then
              [389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571]
            else
              [577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761]
        else
          if j ≤ 5 then
            if j ≤ 4 then
              [769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953]
            else
              [967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151]
          else
            if j ≤ 6 then
              [1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327]
            else
              [1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531]
      else
        if j ≤ 11 then
          if j ≤ 9 then
            if j ≤ 8 then
              [1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723]
            else
              [1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913]
          else
            if j ≤ 10 then
              [1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111]
            else
              [2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297]
        else
          if j ≤ 13 then
            if j ≤ 12 then
              [2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477]
            else
              [2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687]
          else
            if j ≤ 14 then
              [2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879]
            else
              [2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067]
    else
      if j ≤ 23 then
        if j ≤ 19 then
          if j ≤ 17 then
            if j ≤ 16 then
              [3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259]
            else
              [3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449]
          else
            if j ≤ 18 then
              [3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643]
            else
              [3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833]
        else
          if j ≤ 21 then
            if j ≤ 20 then
              [3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027]
            else
              [4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219]
          else
            if j ≤ 22 then
              [4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409]
            else
              [4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603]
      else
        if j ≤ 27 then
          if j ≤ 25 then
            if j ≤ 24 then
              [4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799]
            else
              [4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987]
          else
            if j ≤ 26 then
              [4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179]
            else
              [5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351]
        else
          if j ≤ 29 then
            if j ≤ 28 then
              [5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563]
            else
              [5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749]
          else
            if j ≤ 30 then
              [5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939]
            else
              [5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143]
  else
    if j ≤ 47 then
      if j ≤ 39 then
        if j ≤ 35 then
          if j ≤ 33 then
            if j ≤ 32 then
              [6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329]
            else
              [6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521]
          else
            if j ≤ 34 then
              [6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719]
            else
              [6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911]
        else
          if j ≤ 37 then
            if j ≤ 36 then
              [6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103]
            else
              [7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283]
          else
            if j ≤ 38 then
              [7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487]
            else
              [7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673]
      else
        if j ≤ 43 then
          if j ≤ 41 then
            if j ≤ 40 then
              [7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867]
            else
              [7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059]
          else
            if j ≤ 42 then
              [8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243]
            else
              [8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447]
        else
          if j ≤ 45 then
            if j ≤ 44 then
              [8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629]
            else
              [8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831]
          else
            if j ≤ 46 then
              [8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013]
            else
              [9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209]
    else
      if j ≤ 55 then
        if j ≤ 51 then
          if j ≤ 49 then
            if j ≤ 48 then
              [9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403]
            else
              [9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587]
          else
            if j ≤ 50 then
              [9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791]
            else
              [9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973]
        else
          if j ≤ 53 then
            if j ≤ 52 then
              [10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169]
            else
              [10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357]
          else
            if j ≤ 54 then
              [10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559]
            else
              [10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739]
      else
        if j ≤ 59 then
          if j ≤ 57 then
            if j ≤ 56 then
              [10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939]
            else
              [10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131]
          else
            if j ≤ 58 then
              [11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321]
            else
              [11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519]
        else
          if j ≤ 61 then
            if j ≤ 60 then
              [11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701]
            else
              [11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903]
          else
            [11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987]

def roughAll (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' (lo/192) (hi/192+1-lo/192)).all fun j =>
    (roughChunk j).all fun p => decide (p < lo ∨ hi ≤ p) || f p

private def checkRough (j x : ℕ) : Bool :=
  decide (x ≤ 7 ∨ 12000 ≤ x) ||
    [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109].any
      (fun d => decide (1 < d ∧ d < x ∧ x % d = 0)) || (roughChunk j).contains x

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
private lemma roughCoverage :
    (List.range 63).all (fun j => (List.range' (192*j) 192).all (checkRough j)) = true := by
  decide +kernel

private lemma roughMem {r : ℕ} (pr : r.Prime) (lb : 7 < r) (ub : r < 12000) :
    r ∈ roughChunk (r/192) := by
  have covered := List.all_eq_true.mp roughCoverage (r/192) (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp covered r
    (List.mem_range'.mpr ⟨r%192,by omega,by omega⟩)
  simp only [checkRough,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.contains_iff_mem] at ok
  rcases ok with ((h|⟨d,_,hd,le,mod⟩)|hit)
  · omega
  · have := pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero mod)
    omega
  · exact hit

lemma roughAll_ok {lo hi r : ℕ} {f : ℕ → Bool} (h : roughAll lo hi f = true)
    (pr : r.Prime) (lb : 7 < r) (ub : r < 12000) (rl : lo ≤ r) (rh : r < hi) :
    f r = true := by
  have step := List.all_eq_true.mp h (r/192)
    (List.mem_range'.mpr ⟨r/192-lo/192,by omega,by omega⟩)
  have ok := List.all_eq_true.mp step r (roughMem pr lb ub)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
  exact ok.resolve_left (by omega)

end Dense105

open Finset
namespace Dense105

theorem threeBase {n u : ℕ} (eq : n = 3*u) (odd : Odd n)
    (avoid : ¬ 9 ∣ n) : Nat.Coprime 3 u ∧ sigmaD n = 4*sigmaD u ∧
    ∀ r : ℕ, r.Prime → r ∣ u → 3 < r := by
  have nd : ¬ 3 ∣ u := by
    intro h
    rw [eq] at avoid
    exact avoid (Nat.mul_dvd_mul_left 3 h)
  have cp := Nat.prime_three.coprime_iff_not_dvd.mpr nd
  refine ⟨cp,?_,?_⟩
  · rw [eq,show sigmaD (3*u) = sigmaD 3*sigmaD u from cp.sum_divisors_mul,
      show sigmaD 3 = 4 by decide]
  · intro r pr dv
    have two := pr.two_le
    have rn : r ≠ 2 := by
      intro e
      have ev : 2 ∣ n := dvd_trans (e ▸ dv) (by rw [eq]; exact dvd_mul_left _ _)
      obtain ⟨k,h⟩ := odd
      omega
    have rn' : r ≠ 3 := fun e => nd (e ▸ dv)
    omega

lemma tiny_start {n : ℕ} (cap : n < 10^21) (odd : Odd n) (mult : 525 ∣ n)
    (avoid : ¬ 9 ∣ n) (prim : ∀ x ∈ n.properDivisors, x.Deficient)
    (he : weight n.properDivisors - n = 2 ∨ weight n.properDivisors - n = 14) :
    ∃ a b v d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ TinyStage (3*5^a*7^b) (2*sigmaD (5^a)*sigmaD (7^b)) 7 v d := by
  obtain ⟨u,eu⟩ := dvd_trans (by decide : 3 ∣ 525) mult
  obtain ⟨cp,eq,rough⟩ := threeBase eu odd avoid
  obtain ⟨d,hd,ed⟩ : ∃ d : ℕ, (d = 1 ∨ d = 7) ∧ 3*u + d = 2*sigmaD u := by
    have e := sigmaJoin n
    rcases he with h|h
    · exact ⟨1,.inl rfl,by omega⟩
    · exact ⟨7,.inr rfl,by omega⟩
  have five : 5 ∣ u := by
    have d15 : 3*5 ∣ 3*u := eu ▸ dvd_trans (by decide : 3*5 ∣ 525) mult
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) d15
  have seven : 7 ∣ u := by
    have d21 : 3*7 ∣ 3*u := eu ▸ dvd_trans (by decide : 3*7 ∣ 525) mult
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) d21
  have un : 0 < u := by obtain ⟨k,h⟩ := odd; omega
  have st : TinyStage 3 2 3 u d := by
    refine ⟨by decide,by decide,un,by decide,hd,by omega,ed,rough,?_⟩
    intro t ht tv tu
    have c := (cp.of_dvd_right tv).sum_divisors_mul
    change sigmaD (3*t) = sigmaD 3 * sigmaD t at c
    rw [show sigmaD 3 = 4 by decide] at c
    have h := prim (3*t) (Nat.mem_properDivisors.mpr
      ⟨by rw [eu];exact Nat.mul_dvd_mul_left _ tv,by omega⟩)
    change weight (3*t).properDivisors < 3*t at h
    have z := sigmaJoin (3*t)
    omega
  obtain ⟨p,a,w,ep,pp,ha,hw,ve,_,rw'⟩ := extractBlock
    ((by decide : 1 < 5).trans_le (Nat.le_of_dvd un five))
  have pe : p = 5 := by
    have bound := ep.trans_le (Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) five)
    have lo := rough p pp (ep.symm ▸ Nat.minFac_dvd u)
    have nr : p ≠ 4 := by intro e; rw [e] at pp; exact (by decide : ¬ Nat.Prime 4) pp
    omega
  subst p
  rw [pe] at ve rw'
  have step := st.next (by decide : Nat.Prime 5) (by decide) hw ve rw'
  have sw : 7 ∣ w := by
    rw [ve] at seven
    rcases (by decide : Nat.Prime 7).dvd_mul.mp seven with hs|hs
    · exact ((by decide : ¬ 7 ∣ 5) ((by decide : Nat.Prime 7).dvd_of_dvd_pow hs)).elim
    · exact hs
  obtain ⟨q,b,v,eq',qp,hb,hv,we,_,rv⟩ := extractBlock
    ((by decide : 1 < 7).trans_le (Nat.le_of_dvd hw sw))
  have qe : q = 7 := by
    have bound := eq'.trans_le (Nat.minFac_le_of_dvd (by decide : 2 ≤ 7) sw)
    have lo := rw' q qp (eq'.symm ▸ Nat.minFac_dvd w)
    have nr : q ≠ 6 := by intro e; rw [e] at qp; exact (by decide : ¬ Nat.Prime 6) qp
    omega
  rw [qe] at we rv
  exact ⟨a,b,v,d,ha,hb,step.next (by decide) (by decide) hv we rv⟩

end Dense105

namespace Dense105

def tryLow (A B l : ℕ) : ℕ := max (l+1) (B/(A-B)+1)

def tryCut (A B l k : ℕ) : ℕ := max (l+1) ((k*A+(A-B)-1)/(A-B))

def tryK (A B l : ℕ) : ℕ :=
  ([2,3,4,5,6,7,8,9,10,11,12,13].find? (fun k =>
    decide (10^21 ≤ A*(tryCut A B l k)^(k+1)))).getD 13

def cutGood (A B L k : ℕ) : Bool :=
  decide (2 ≤ L ∧ L ≤ 12000 ∧ (A*L^2 ≥ 10^21 ∨
    (A*L^(k+1) ≥ 10^21 ∧ A*(L-1)^k ≥ B*L^k)))

def tryZ (B V : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_ => 0
  | k+1,x,y,z,w =>
    if x*V+7*z < B then z else
      let r := y % x
      let j := w + y / x * z
      if r == 0 then 0 else
        tryZ B V k (x % r) r (z + x/r*j) j

def tryClear (A B : ℕ) : Bool :=
  let V := (10^21-1)/A
  let z := tryZ B V 14 (A%B) B 1 0
  decide (0 < z ∧ (A*z % B)*V+7*z < B)

def screen105 (A B l : ℕ) : Bool :=
  decide (7 % Nat.gcd A B ≠ 0) ||
  if A ≤ B then decide (A+1 ≠ B ∧ A+7 ≠ B) else
    decide ((B-1)%(A-B) ≠ 0 ∧ (B-7)%(A-B) ≠ 0) &&
    (decide (10^21 ≤ A*(tryLow A B l)^2) || tryClear A B)

-- Expensive subtrees are checked as separate kernel lemmas.
def leaves105 : ℕ → List (ℕ × ℕ × ℕ)
  | 4 => [(525, 496, 7),
    (180075, 173662, 7),
    (8823675, 8509934, 7),
    (13125, 12496, 7),
    (4501875, 4375162, 7),
    (328125, 312496, 7),
    (8203125, 7812496, 7)]
  | 3 => [(68418525, 68230256, 19),
    (277725, 274288, 23),
    (441525, 432016, 29),
    (19425, 18848, 37),
    (882525, 854608, 41),
    (22575, 21824, 43),
    (1474725, 1420048, 53),
    (32025, 30752, 61),
    (35175, 33728, 67),
    (151443075, 151259602, 29),
    (6662775, 6599156, 37),
    (7743225, 7641128, 43),
    (6943125, 6910288, 23),
    (11038125, 10884016, 29),
    (406875, 399872, 31),
    (485625, 474848, 37),
    (564375, 549824, 43),
    (800625, 774752, 61),
    (166569375, 166256156, 37),
    (193580625, 192507128, 43),
    (173578125, 172810288, 23),
    (10171875, 9999872, 31)]
  | 2 => [(26939325, 26880224, 97),
    (28605675, 28525952, 103),
    (35271075, 35108864, 127),
    (41936475, 41691776, 151),
    (43602825, 43337504, 157),
    (45269175, 44983232, 163),
    (26933025, 26784992, 61),
    (32231325, 31969184, 73),
    (32653425, 32475104, 41),
    (835275, 829312, 43),
    (54564825, 53961824, 53),
    (1184925, 1168576, 61),
    (1301475, 1281664, 67),
    (1884225, 1847104, 97),
    (2000775, 1960192, 103),
    (37948575, 37602752, 43),
    (1377075, 1353088, 61),
    (1512525, 1484032, 67),
    (1647975, 1614976, 73),
    (2189775, 2138752, 97),
    (2145675, 2091136, 67),
    (2337825, 2275648, 73),
    (27260625, 27191296, 67),
    (29701875, 29590528, 73),
    (39466875, 39187456, 97),
    (41908125, 41586688, 103),
    (29623125, 29440576, 61),
    (32536875, 32289664, 67),
    (34426875, 34089088, 61),
    (37813125, 37388032, 67)]
  | 1 => [(151184775, 150934784, 181),
    (161208075, 160886528, 193),
    (176243025, 175814144, 211),
    (186266325, 185765888, 223),
    (201301275, 200693504, 241),
    (226359525, 225572864, 271),
    (231371175, 230548736, 277),
    (236382825, 235524608, 283),
    (256429425, 255428096, 307),
    (261441075, 260403968, 313),
    (114937725, 114520448, 97),
    (122047275, 121531904, 103),
    (150485475, 149577728, 127),
    (178923675, 177623552, 151),
    (126243075, 125603072, 97),
    (134051925, 133293056, 103),
    (165287325, 164052992, 127),
    (92264025, 92009984, 67),
    (100526475, 100128512, 73),
    (133576275, 132602624, 97),
    (141838725, 140721152, 103),
    (110414325, 109818368, 73)]
  | _ => []

def next105 (A B l : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
    (decide (B < A ∧ (B-1)%(A-B) ≠ 0 ∧ (B-7)%(A-B) ≠ 0) &&
      let low := tryLow A B l
      let k := tryK A B l
      let high := tryCut A B l k
      if 12000 < high then
        decide (10^21 ≤ A*low^3) && tinyWide A B ((10^21-1)/A)
      else
        cutGood A B high k &&
          roughAll low high (fun p => powRun A B p (fun a b => f a b p)))

def walk105 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,A,B,l => screen105 A B l
  | n+1,A,B,l => screen105 A B l ||
    ((leaves105 n).contains (A,B,l) || next105 A B l (walk105 n))

def leaf105 (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  next105 t.1 t.2.1 t.2.2 (walk105 n)

def complete105 : Prop := ∀ n : ℕ, n ≤ 4 → (leaves105 n).all (leaf105 n) = true

def trunk105 : Bool := powRun 3 2 5 (fun a b =>
  powRun a b 7 (fun A B => walk105 5 A B 7))

end Dense105

namespace Dense105

private lemma TinyStage.clearBad {A B l v d : ℕ} (h : TinyStage A B l v d)
    (ok : tryClear A B = true) : False := by
  let V := (10^21-1)/A
  let z := tryZ B V 14 (A%B) B 1 0
  have a : 0 < z ∧ (A*z % B)*V + 7*z < B := of_decide_eq_true ok
  have b : B ∣ (A*z % B)*v + d*z := by
    apply (((Nat.mod_modEq (A*z) B).mul_right v).add_right
      (d*z)).dvd_iff (dvd_refl _) |>.mpr
    rw [mul_right_comm A z v, ← add_mul, h.eq, mul_assoc B]
    exact dvd_mul_right _ _
  have hd := h.hd
  have low := Nat.le_of_dvd (Nat.add_pos_right _ (Nat.mul_pos (by omega : 0 < d) a.1)) b
  exact a.2.not_ge (low.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h.cap')
    (Nat.mul_le_mul_right _ (by omega))))

private lemma TinyStage.composite {A B l v d : ℕ} (h : TinyStage A B l v d)
    (lt : B < A) (one : (B-1)%(A-B) ≠ 0) (sev : (B-7)%(A-B) ≠ 0) :
    1 < v ∧ ¬v.Prime := by
  constructor
  · have hv := h.hv
    by_contra! hh
    have he := h.eq
    rw [show v = 1 by omega, show sigmaD 1 = 1 by simp [sigmaD,weight],mul_one,mul_one] at he
    omega
  intro vp
  have e := h.eq
  rw [show sigmaD v = v+1 from vp.sum_divisors,mul_add,mul_one] at e
  have f : B-d = (A-B)*v := by
    rw [Nat.sub_mul]
    omega
  have g : (B-d)%(A-B) = 0 := Nat.mod_eq_zero_of_dvd ⟨v,f⟩
  rcases h.hd with rfl|rfl <;> contradiction

private lemma TinyStage.lo_bound {A B l v d : ℕ} (h : TinyStage A B l v d)
    (hv : 1 < v) (np : ¬v.Prime) : tryLow A B l ≤ v.minFac :=
  max_le (h.rough _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd v))
    (h.prime_lower hv np)

private lemma TinyStage.screen_bad {A B l v d : ℕ} (h : TinyStage A B l v d)
    (ok : screen105 A B l = true) : False := by
  unfold screen105 at ok
  have rest := (Bool.or_eq_true_iff.mp ok).resolve_left
    (fun e => (of_decide_eq_true e) (Nat.mod_eq_zero_of_dvd h.dvd))
  split at rest
  · have eqv : v = 1 := by
      have hv := h.hv
      by_contra! hh
      have q := h.prim 1 (by decide) (one_dvd _) (by omega)
      rw [show sigmaD 1 = 1 by simp [sigmaD,weight],mul_one,mul_one] at q
      omega
    have q := h.eq
    rw [eqv,show sigmaD 1 = 1 by simp [sigmaD,weight],mul_one,mul_one] at q
    have e := of_decide_eq_true rest
    have d := h.hd
    omega
  obtain ⟨cond,b⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨u,w⟩ := of_decide_eq_true cond
  obtain ⟨hv,np⟩ := h.composite (by omega) u w
  rcases Bool.or_eq_true_iff.mp b with b|b
  · have cap := Nat.mul_le_mul_left A ((Nat.pow_le_pow_left (h.lo_bound hv np) 2).trans
      (Nat.minFac_sq_le_self h.hv np))
    exact h.cap.not_ge ((of_decide_eq_true b).trans cap)
  exact h.clearBad b

private lemma walk105_bad (allDone : complete105) (n : ℕ) (ncap : n ≤ 5) {A B l v d : ℕ}
    (h : TinyStage A B l v d) (hl : 7 ≤ l) (ok : walk105 n A B l = true) : False := by
  induction n generalizing A B l v with
  | zero => rw [walk105] at ok; exact h.screen_bad ok
  | succ n ih =>
    rw [walk105] at ok
    have r := (Bool.or_eq_true_iff.mp ok).resolve_left h.screen_bad
    have nx : next105 A B l (walk105 n) = true := by
      rcases Bool.or_eq_true_iff.mp r with listed | direct
      · exact List.all_eq_true.mp (allDone n (by omega)) (A,B,l)
          (List.contains_iff_mem.mp listed)
      · exact direct
    unfold next105 at nx
    obtain ⟨cd,c⟩ := Bool.and_eq_true_iff.mp nx
    obtain ⟨lt,one,sev⟩ := of_decide_eq_true cd
    obtain ⟨hv,np⟩ := h.composite lt one sev
    have low := h.lo_bound hv np
    let k := tryK A B l
    let U := tryCut A B l k
    change (if 12000 < U then _ else _) = true at c
    split at c
    · obtain ⟨cube,wide⟩ := Bool.and_eq_true_iff.mp c
      have cube' : v < v.minFac^3 := by
        by_contra! no
        exact h.cap.not_ge ((of_decide_eq_true cube).trans
          (Nat.mul_le_mul_left A ((Nat.pow_le_pow_left low 3).trans no)))
      exact tinyWide_false h.ha h.hb h.hd hv np h.cap' cube' h.eq wide
    obtain ⟨cap,all⟩ := Bool.and_eq_true_iff.mp c
    unfold cutGood at cap
    obtain ⟨lo,hi,rat⟩ := of_decide_eq_true cap
    have high := h.cut hv np lo rat
    obtain ⟨p,a,w,pe,pp,ha,hw,eq,_,rough⟩ := extractBlock hv
    have pl := h.rough p pp (pe.symm ▸ Nat.minFac_dvd v)
    have ub : p < U := pe.symm ▸ high
    have use := roughAll_ok all pp (lt_of_le_of_lt hl pl) (lt_of_lt_of_le ub hi)
      (pe.symm ▸ low) ub
    have step := h.next pp pl hw eq rough
    have bnd : A*p^a < 10^21 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) step.cap
    have walk := powRun_ok pp ha bnd use
    exact ih (by omega) step (by omega) walk

theorem tiny_of_rows (done : complete105) (top : trunk105 = true)
    {n : ℕ} (cap : n < 10^21) (odd : Odd n) (mult : 525 ∣ n)
    (avoid : ¬ 9 ∣ n) (prim : ∀ x ∈ n.properDivisors, x.Deficient)
    (he : weight n.properDivisors - n = 2 ∨ weight n.properDivisors - n = 14) :
    False := by
  obtain ⟨a,b,v,d,ha,hb,st⟩ := tiny_start cap odd mult avoid prim he
  have bnd : 3*5^a*7^b < 10^21 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ st.hv) st.cap
  have first : 3*5^a < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (pow_pos (by decide) b)) bnd
  unfold trunk105 at top
  have w := powRun_ok (by decide) ha first top
  have row := powRun_ok (by decide) hb bnd w
  exact walk105_bad done 5 le_rfl st le_rfl row

end Dense105

namespace Dense105
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_0 : leaf105 4 (525, 496, 7) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_1 : leaf105 4 (180075, 173662, 7) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_2 : leaf105 4 (8823675, 8509934, 7) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_3 : leaf105 4 (13125, 12496, 7) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_4 : leaf105 4 (4501875, 4375162, 7) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_5 : leaf105 4 (328125, 312496, 7) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_6 : leaf105 4 (8203125, 7812496, 7) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_7 : leaf105 3 (68418525, 68230256, 19) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_8 : leaf105 3 (277725, 274288, 23) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_9 : leaf105 3 (441525, 432016, 29) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_10 : leaf105 3 (19425, 18848, 37) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_11 : leaf105 3 (882525, 854608, 41) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_12 : leaf105 3 (22575, 21824, 43) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_13 : leaf105 3 (1474725, 1420048, 53) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_14 : leaf105 3 (32025, 30752, 61) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_15 : leaf105 3 (35175, 33728, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_16 : leaf105 3 (151443075, 151259602, 29) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_17 : leaf105 3 (6662775, 6599156, 37) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_18 : leaf105 3 (7743225, 7641128, 43) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_19 : leaf105 3 (6943125, 6910288, 23) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_20 : leaf105 3 (11038125, 10884016, 29) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_21 : leaf105 3 (406875, 399872, 31) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_22 : leaf105 3 (485625, 474848, 37) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_23 : leaf105 3 (564375, 549824, 43) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_24 : leaf105 3 (800625, 774752, 61) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_25 : leaf105 3 (166569375, 166256156, 37) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_26 : leaf105 3 (193580625, 192507128, 43) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_27 : leaf105 3 (173578125, 172810288, 23) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_28 : leaf105 3 (10171875, 9999872, 31) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_29 : leaf105 2 (26939325, 26880224, 97) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_30 : leaf105 2 (28605675, 28525952, 103) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_31 : leaf105 2 (35271075, 35108864, 127) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_32 : leaf105 2 (41936475, 41691776, 151) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_33 : leaf105 2 (43602825, 43337504, 157) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_34 : leaf105 2 (45269175, 44983232, 163) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_35 : leaf105 2 (26933025, 26784992, 61) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_36 : leaf105 2 (32231325, 31969184, 73) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_37 : leaf105 2 (32653425, 32475104, 41) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_38 : leaf105 2 (835275, 829312, 43) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_39 : leaf105 2 (54564825, 53961824, 53) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_40 : leaf105 2 (1184925, 1168576, 61) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_41 : leaf105 2 (1301475, 1281664, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_42 : leaf105 2 (1884225, 1847104, 97) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_43 : leaf105 2 (2000775, 1960192, 103) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_44 : leaf105 2 (37948575, 37602752, 43) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_45 : leaf105 2 (1377075, 1353088, 61) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_46 : leaf105 2 (1512525, 1484032, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_47 : leaf105 2 (1647975, 1614976, 73) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_48 : leaf105 2 (2189775, 2138752, 97) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_49 : leaf105 2 (2145675, 2091136, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_50 : leaf105 2 (2337825, 2275648, 73) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_51 : leaf105 2 (27260625, 27191296, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_52 : leaf105 2 (29701875, 29590528, 73) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_53 : leaf105 2 (39466875, 39187456, 97) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_54 : leaf105 2 (41908125, 41586688, 103) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_55 : leaf105 2 (29623125, 29440576, 61) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_56 : leaf105 2 (32536875, 32289664, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_57 : leaf105 2 (34426875, 34089088, 61) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_58 : leaf105 2 (37813125, 37388032, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_59 : leaf105 1 (151184775, 150934784, 181) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_60 : leaf105 1 (161208075, 160886528, 193) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_61 : leaf105 1 (176243025, 175814144, 211) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_62 : leaf105 1 (186266325, 185765888, 223) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_63 : leaf105 1 (201301275, 200693504, 241) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_64 : leaf105 1 (226359525, 225572864, 271) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_65 : leaf105 1 (231371175, 230548736, 277) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_66 : leaf105 1 (236382825, 235524608, 283) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_67 : leaf105 1 (256429425, 255428096, 307) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_68 : leaf105 1 (261441075, 260403968, 313) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_69 : leaf105 1 (114937725, 114520448, 97) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_70 : leaf105 1 (122047275, 121531904, 103) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_71 : leaf105 1 (150485475, 149577728, 127) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_72 : leaf105 1 (178923675, 177623552, 151) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_73 : leaf105 1 (126243075, 125603072, 97) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_74 : leaf105 1 (134051925, 133293056, 103) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_75 : leaf105 1 (165287325, 164052992, 127) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_76 : leaf105 1 (92264025, 92009984, 67) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_77 : leaf105 1 (100526475, 100128512, 73) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_78 : leaf105 1 (133576275, 132602624, 97) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_79 : leaf105 1 (141838725, 140721152, 103) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem auxLeaf105_80 : leaf105 1 (110414325, 109818368, 73) = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem trunk_done105 : trunk105 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem leaves_done105 : complete105 := by
  intro n hn
  interval_cases n <;>
    simp only [leaves105,List.all_cons,List.all_nil,Bool.true_and,
      auxLeaf105_0, auxLeaf105_1, auxLeaf105_2, auxLeaf105_3, auxLeaf105_4, auxLeaf105_5,
      auxLeaf105_6, auxLeaf105_7, auxLeaf105_8, auxLeaf105_9, auxLeaf105_10, auxLeaf105_11,
      auxLeaf105_12, auxLeaf105_13, auxLeaf105_14, auxLeaf105_15, auxLeaf105_16, auxLeaf105_17,
      auxLeaf105_18, auxLeaf105_19, auxLeaf105_20, auxLeaf105_21, auxLeaf105_22, auxLeaf105_23,
      auxLeaf105_24, auxLeaf105_25, auxLeaf105_26, auxLeaf105_27, auxLeaf105_28, auxLeaf105_29,
      auxLeaf105_30, auxLeaf105_31, auxLeaf105_32, auxLeaf105_33, auxLeaf105_34, auxLeaf105_35,
      auxLeaf105_36, auxLeaf105_37, auxLeaf105_38, auxLeaf105_39, auxLeaf105_40, auxLeaf105_41,
      auxLeaf105_42, auxLeaf105_43, auxLeaf105_44, auxLeaf105_45, auxLeaf105_46, auxLeaf105_47,
      auxLeaf105_48, auxLeaf105_49, auxLeaf105_50, auxLeaf105_51, auxLeaf105_52, auxLeaf105_53,
      auxLeaf105_54, auxLeaf105_55, auxLeaf105_56, auxLeaf105_57, auxLeaf105_58, auxLeaf105_59,
      auxLeaf105_60, auxLeaf105_61, auxLeaf105_62, auxLeaf105_63, auxLeaf105_64, auxLeaf105_65,
      auxLeaf105_66, auxLeaf105_67, auxLeaf105_68, auxLeaf105_69, auxLeaf105_70, auxLeaf105_71,
      auxLeaf105_72, auxLeaf105_73, auxLeaf105_74, auxLeaf105_75, auxLeaf105_76, auxLeaf105_77,
      auxLeaf105_78, auxLeaf105_79, auxLeaf105_80]

theorem tiny_impossible {n : ℕ} (cap : n < 10^21) (odd : Odd n) (mult : 525 ∣ n)
    (avoid : ¬ 9 ∣ n) (prim : ∀ x ∈ n.properDivisors, x.Deficient)
    (he : weight n.properDivisors - n = 2 ∨ weight n.properDivisors - n = 14) :
    False :=
  tiny_of_rows leaves_done105 trunk_done105 cap odd mult avoid prim he

end Dense105

open Finset
namespace Dense105

private lemma byComplement {n a : ℕ} (hn : 0 < n) (ab : n.Abundant) (d : a ∣ n)
    (hit : ∃ T ⊆ a.properDivisors, weight T = weight n.properDivisors - n) :
    n.Pseudoperfect := by
  obtain ⟨T,sub,e⟩ := hit
  have sub' : T ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hx)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans dvd d,lt.trans_le (Nat.le_of_dvd hn d)⟩
  refine ⟨hn,n.properDivisors \ T,sdiff_subset,?_⟩
  have eq := Finset.sum_sdiff (f := fun x => x) sub'
  change n < weight n.properDivisors at ab
  unfold weight at e ab
  omega

private lemma remFour {n : ℕ} (odd : Odd n) (ab : n.Abundant)
    (dv : 105 ∣ n) (avoid : ¬ 9 ∣ n) :
    (weight n.properDivisors - n)%4 = 2 := by
  obtain ⟨u,eu⟩ := dvd_trans (by decide : 3 ∣ 105) dv
  obtain ⟨_,eq,_⟩ := threeBase eu odd avoid
  have h := sigmaJoin n
  obtain ⟨k,eo⟩ := odd
  change n < weight n.properDivisors at ab
  omega

private lemma remTwelve {n : ℕ} (dv : 105 ∣ n) (ab : n.Abundant) (five : ¬525 ∣ n)
    (h : (weight n.properDivisors - n)%4 = 2) :
    (weight n.properDivisors - n)%12 = 6 := by
  obtain ⟨m,em⟩ := dv
  have eq : n = 5*(21*m) := by omega
  have nd : ¬5 ∣ m := by intro hm; rw [em] at five; exact five (Nat.mul_dvd_mul_left 105 hm)
  have cp : Nat.Coprime 5 (21*m) := by
    have pp : Nat.Prime 5 := by decide
    exact pp.coprime_iff_not_dvd.mpr fun f => nd ((pp.dvd_mul.mp f).resolve_left (by decide))
  have s : sigmaD n = 6*sigmaD (21*m) := by
    rw [eq,show sigmaD (5*(21*m)) = sigmaD 5*sigmaD (21*m) from cp.sum_divisors_mul,
      show sigmaD 5 = 6 by decide]
  have z := sigmaJoin n
  change n < weight n.properDivisors at ab
  omega

private lemma smallFive {E : ℕ} (rem : E%4 = 2) (hi : E ≤ 122) (ex : ¬(E=2 ∨ E=14)) :
    ∃ T ⊆ (525 : ℕ).properDivisors, weight T = E := by
  by_cases lo : 18 ≤ E
  · exact small_525 rem lo hi
  have : E = 6 ∨ E = 10 := by omega
  rcases this with rfl|rfl
  · exact ⟨{1,5},by decide +kernel,by decide +kernel⟩
  · exact ⟨{3,7},by decide +kernel,by decide +kernel⟩

private lemma miniCase {n : ℕ} (odd : Odd n) (ab : n.Abundant)
    (dv : 105 ∣ n) (nine : ¬ 9 ∣ n) (cap : n < 10^21) (five : ¬525 ∣ n) :
    Cases n ∧ (weight n.properDivisors - n ≤ 122 → n.Pseudoperfect) := by
  have pos : 0 < n := by obtain ⟨k,h⟩ := odd; omega
  have mod := remTwelve dv ab five (remFour odd ab dv nine)
  obtain ⟨m,eq⟩ := dv
  have low : 1 < m := by
    have mm : m ≠ 1 := by
      intro h
      have hn : n = 105 := by omega
      rw [hn] at ab
      exact (by decide +kernel : ¬(105 : ℕ).Abundant) ab
    omega
  have small := Nat.minFac_dvd m
  have pp := Nat.minFac_prime (show m ≠ 1 by omega)
  have bound : 5 ≤ m.minFac := by
    have two : ¬ 2 ∣ m := by
      intro h
      have en : 2 ∣ n := by rw [eq];exact dvd_mul_of_dvd_right h 105
      obtain ⟨k,t⟩ := odd
      omega
    have three : ¬ 3 ∣ m := by
      intro h
      rw [eq] at nine
      exact nine (Nat.mul_dvd_mul (by decide : 3 ∣ 105) h)
    have s2 : m.minFac ≠ 2 := fun z => two (z ▸ small)
    have s3 : m.minFac ≠ 3 := fun z => three (z ▸ small)
    have s4 : m.minFac ≠ 4 := by intro z; rw [z] at pp; exact (by decide : ¬Nat.Prime 4) pp
    have := pp.two_le
    omega
  have c : 105*m < 10^21 := eq ▸ cap
  have a : (105*m).Abundant := eq ▸ ab
  by_cases seven : 735 ∣ n
  · have sm : 7 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 105)
      (show 105*7 ∣ 105*m by rw [← eq];exact seven)
    have se : m.minFac = 7 := by
      have s5 : m.minFac ≠ 5 := by
        intro h
        rw [h] at small
        rw [eq] at five
        exact five (Nat.mul_dvd_mul_left 105 small)
      have s6 : m.minFac ≠ 6 := by intro z; rw [z] at pp; exact (by decide : ¬Nat.Prime 6) pp
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 7) sm
      omega
    obtain ⟨q,hq,ql,qh,qd⟩ := sevenExtract low se c a
    rw [← eq] at qd
    exact ⟨.inr (.inl ⟨q,hq,ql,qh,qd,five⟩),fun he => byComplement pos ab seven
      (small_one (p:=7) (by decide) (by decide) (by decide) mod he)⟩
  obtain ⟨p,hp,pl,pm,sel⟩ := primes105 low c (sigma105 a) bound
  rcases sel with ph|⟨lo,hi,q,hq,lt,pq,qh,q73⟩
  · have pd : 105*p ∣ n := by rw [eq];exact Nat.mul_dvd_mul_left 105 pm
    have u : 11 ≤ p := by
      have np5 : p ≠ 5 := by intro h;rw [h] at pd;exact five pd
      have np7 : p ≠ 7 := by intro h;rw [h] at pd;exact seven pd
      by_contra! z
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    exact ⟨.inr (.inr (.inl ⟨p,hp,u,ph,pd,five,seven⟩)),fun he =>
      byComplement pos ab pd (small_one hp pl ph mod he)⟩
  · have pd : 105*p*q ∣ n := by rw [eq,mul_assoc]; exact Nat.mul_dvd_mul_left 105 pq
    exact ⟨.inr (.inr (.inr ⟨p,q,hp,hq,lo,hi,lt,qh,pd,five,seven⟩)),fun he =>
      byComplement pos ab pd (small_two hp hq lo hi lt qh mod he
        (fun e f => ((q73 e).not_ge f).elim))⟩

theorem endGame (af : Afford) (sp : Special)
    (endTiny : ∀ {n : ℕ}, n < 10^21 → Odd n → 525 ∣ n → ¬ 9 ∣ n →
      (∀ x ∈ n.properDivisors, x.Deficient) →
      (weight n.properDivisors - n = 2 ∨ weight n.properDivisors - n = 14) → False)
    (endLarge : ∀ {n : ℕ}, n < 10^21 → Odd n → 105 ∣ n → ¬ 9 ∣ n → n.Abundant →
      (∀ d ∈ n.properDivisors, d.Deficient) → 123 ≤ weight n.properDivisors - n →
      Cases n → Afford → Special → n.Pseudoperfect) :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 105 ∣ n →
      ¬ 9 ∣ n → n.Pseudoperfect := by
  intro n cap odd ab prim dv nine
  by_cases five : 525 ∣ n
  · by_cases h : 123 ≤ weight n.properDivisors - n
    · exact endLarge cap odd dv nine ab prim h (.inl five) af sp
    have pos : 0 < n := by obtain ⟨k,e⟩ := odd; omega
    exact byComplement pos ab five (smallFive (remFour odd ab dv nine) (by omega)
      (endTiny cap odd five nine prim))
  obtain ⟨cases',small⟩ := miniCase odd ab dv nine cap five
  rcases Nat.lt_or_ge (weight n.properDivisors - n) 123 with h|h
  · exact small (by omega)
  · exact endLarge cap odd dv nine ab prim h cases' af sp
end Dense105


namespace Dense1155

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1151 : tinyRow 1151 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1153 : tinyRow 1153 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1163 : tinyRow 1163 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1171 : tinyRow 1171 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1181 : tinyRow 1181 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1187 : tinyRow 1187 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1193 : tinyRow 1193 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1201 : tinyRow 1201 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1213 : tinyRow 1213 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1217 : tinyRow 1217 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1223 : tinyRow 1223 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1229 : tinyRow 1229 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1231 : tinyRow 1231 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1237 : tinyRow 1237 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1249 : tinyRow 1249 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1259 : tinyRow 1259 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1277 : tinyRow 1277 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1279 : tinyRow 1279 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1283 : tinyRow 1283 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1289 : tinyRow 1289 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1291 : tinyRow 1291 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1297 : tinyRow 1297 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1301 : tinyRow 1301 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1303 : tinyRow 1303 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1307 : tinyRow 1307 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1319 : tinyRow 1319 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1321 : tinyRow 1321 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1327 : tinyRow 1327 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1361 : tinyRow 1361 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1367 : tinyRow 1367 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1373 : tinyRow 1373 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1381 : tinyRow 1381 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1399 : tinyRow 1399 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1409 : tinyRow 1409 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1423 : tinyRow 1423 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1427 : tinyRow 1427 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1429 : tinyRow 1429 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1433 : tinyRow 1433 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1439 : tinyRow 1439 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1447 : tinyRow 1447 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1451 : tinyRow 1451 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1453 : tinyRow 1453 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1459 : tinyRow 1459 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1471 : tinyRow 1471 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1481 : tinyRow 1481 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1483 : tinyRow 1483 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1487 : tinyRow 1487 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1489 : tinyRow 1489 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1493 : tinyRow 1493 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1499 : tinyRow 1499 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1511 : tinyRow 1511 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1523 : tinyRow 1523 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1531 : tinyRow 1531 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1543 : tinyRow 1543 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1549 : tinyRow 1549 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1553 : tinyRow 1553 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1559 : tinyRow 1559 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1567 : tinyRow 1567 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1571 : tinyRow 1571 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1579 : tinyRow 1579 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1583 : tinyRow 1583 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1597 : tinyRow 1597 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1601 : tinyRow 1601 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1607 : tinyRow 1607 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1609 : tinyRow 1609 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1613 : tinyRow 1613 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1619 : tinyRow 1619 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1621 : tinyRow 1621 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1627 : tinyRow 1627 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1637 : tinyRow 1637 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1657 : tinyRow 1657 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1663 : tinyRow 1663 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1667 : tinyRow 1667 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1669 : tinyRow 1669 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1693 : tinyRow 1693 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1697 : tinyRow 1697 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1699 : tinyRow 1699 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1709 : tinyRow 1709 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1721 : tinyRow 1721 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1723 : tinyRow 1723 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1733 : tinyRow 1733 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1741 : tinyRow 1741 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1747 : tinyRow 1747 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1753 : tinyRow 1753 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1759 : tinyRow 1759 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1777 : tinyRow 1777 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1783 : tinyRow 1783 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1787 : tinyRow 1787 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1789 : tinyRow 1789 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1801 : tinyRow 1801 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1811 : tinyRow 1811 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1823 : tinyRow 1823 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1831 : tinyRow 1831 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1847 : tinyRow 1847 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1861 : tinyRow 1861 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1867 : tinyRow 1867 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1871 : tinyRow 1871 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1873 : tinyRow 1873 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1877 : tinyRow 1877 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1879 : tinyRow 1879 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1889 : tinyRow 1889 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1901 : tinyRow 1901 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1907 : tinyRow 1907 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem row_1913 : tinyRow 1913 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem tiny_rows : seedP.all tinyRow = true := by
  simp only [seedP, List.all_cons, List.all_nil, Bool.true_and,
    row_1151, row_1153, row_1163, row_1171, row_1181, row_1187,
    row_1193, row_1201, row_1213, row_1217, row_1223, row_1229,
    row_1231, row_1237, row_1249, row_1259, row_1277, row_1279,
    row_1283, row_1289, row_1291, row_1297, row_1301, row_1303,
    row_1307, row_1319, row_1321, row_1327, row_1361, row_1367,
    row_1373, row_1381, row_1399, row_1409, row_1423, row_1427,
    row_1429, row_1433, row_1439, row_1447, row_1451, row_1453,
    row_1459, row_1471, row_1481, row_1483, row_1487, row_1489,
    row_1493, row_1499, row_1511, row_1523, row_1531, row_1543,
    row_1549, row_1553, row_1559, row_1567, row_1571, row_1579,
    row_1583, row_1597, row_1601, row_1607, row_1609, row_1613,
    row_1619, row_1621, row_1627, row_1637, row_1657, row_1663,
    row_1667, row_1669, row_1693, row_1697, row_1699, row_1709,
    row_1721, row_1723, row_1733, row_1741, row_1747, row_1753,
    row_1759, row_1777, row_1783, row_1787, row_1789, row_1801,
    row_1811, row_1823, row_1831, row_1847, row_1861, row_1867,
    row_1871, row_1873, row_1877, row_1879, row_1889, row_1901,
    row_1907, row_1913]

end Dense1155
open Dense1155

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3.H3 :=
  Dense105.endGame Dense105.affordProof
    (special seedCertificate (small_from_rows extracted tiny_rows))
    Dense105.tiny_impossible Dense105.finish
