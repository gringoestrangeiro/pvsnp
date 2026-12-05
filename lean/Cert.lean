import GuardedPooling.OneInThree

/-!
# Refutation certificates, and a checker proven sound for every formula

A certificate is a list of steps. Each step adds one fact to a growing list; a fact is a
statement about a 0/1 assignment `s`:

* `two m b`: the xor of `s v` over the variables `v` in the bitset `m` is `b` (mod 2);
* `three p q r`: the sum of `s v` over `p` plus twice the sum over `q` is ≡ `r` (mod 3);
* `bot`: contradiction.

Steps:

* `parity i`, `mod3 i`: the mod-2 / mod-3 equation of row `i`;
* `comb2 ids`, `comb3 ids`: a sum of earlier facts (mod 2 / mod 3);
* `table vs prem rows res`: `res` follows from earlier facts `prem` and rows `rows`, checked
  on every 0/1 assignment of the at most 8 variables `vs` they mention;
* `split v left right res`: `left` (with `s v = 0` assumed) and `right` (with `s v = 1`)
  each derive every fact in `res`, or a contradiction.

`refutes_sound`: if `refutes rows cert = true`, the rows have no solution. This holds for
every formula and every certificate. How the certificate was found does not matter.
-/

open GuardedPooling

namespace Cert

abbrev Triple := OneInThree.Triple

/-! ## Facts and their meaning -/

inductive Fact where
  | two (m : Nat) (b : Bool)
  | three (p q : Nat) (r : Nat)
  | bot
deriving DecidableEq, Repr, Inhabited

/-- Xor of `s v` over the variables `v < n` in the bitset `m`. -/
def sem2 (s : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => (m.testBit k && s k) != sem2 s m k

/-- Mod-3 coefficient of `v`: 1 if in `p`, 2 if in `q`. -/
def coef3 (p q v : Nat) : Nat := (p.testBit v).toNat + 2 * (q.testBit v).toNat

/-- Sum of `coef3 · s v` over the variables `v < n`. -/
def sem3 (s : Nat → Bool) (p q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => coef3 p q k * (s k).toNat + sem3 s p q k

def Fact.holds (n : Nat) (s : Nat → Bool) : Fact → Prop
  | .two m b => sem2 s m n = b
  | .three p q r => sem3 s p q n % 3 = r % 3
  | .bot => False

def Fact.check (n : Nat) (s : Nat → Bool) : Fact → Bool
  | .two m b => sem2 s m n == b
  | .three p q r => sem3 s p q n % 3 == r % 3
  | .bot => false

theorem Fact.check_iff (n : Nat) (s : Nat → Bool) (f : Fact) : f.check n s = true ↔ f.holds n s := by
  cases f <;> simp [Fact.check, Fact.holds]

/-- Facts that can never hold. -/
def Fact.isContra : Fact → Bool
  | .two m b => m == 0 && b
  | .three p q r => p == 0 && q == 0 && r % 3 != 0
  | .bot => true

/-! ## Lemmas about the meaning -/

theorem sem2_xor (s : Nat → Bool) (a b n : Nat) : sem2 s (a ^^^ b) n = (sem2 s a n != sem2 s b n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sem2, Nat.testBit_xor, ih]
    cases a.testBit k <;> cases b.testBit k <;> cases s k <;> cases sem2 s a k <;> cases sem2 s b k <;> rfl

theorem sem2_zero (s : Nat → Bool) (n : Nat) : sem2 s 0 n = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sem2, ih]

theorem sem2_pow (s : Nat → Bool) (v n : Nat) : sem2 s (2 ^ v) n = (decide (v < n) && s v) := by
  induction n with
  | zero => simp [sem2]
  | succ k ih =>
    simp only [sem2, Nat.testBit_two_pow, ih]
    by_cases hv : v = k
    · subst hv; simp
    · have h1 : decide (v = k) = false := by simp [hv]
      have h2 : decide (v < k + 1) = decide (v < k) := by
        simp only [decide_eq_decide]; omega
      rw [h1, h2]; simp

theorem sem3_zero (s : Nat → Bool) (n : Nat) : sem3 s 0 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sem3, coef3, ih]

theorem sem3_pow_p (s : Nat → Bool) (v n : Nat) : sem3 s (2 ^ v) 0 n = (decide (v < n) && s v).toNat := by
  induction n with
  | zero => simp [sem3]
  | succ k ih =>
    simp only [sem3, coef3, Nat.testBit_two_pow, Nat.zero_testBit, ih]
    by_cases hv : v = k
    · subst hv; cases s v <;> simp
    · have h2 : decide (v < k + 1) = decide (v < k) := by
        simp only [decide_eq_decide]; omega
      simp [hv, h2]

theorem sem3_pow_q (s : Nat → Bool) (v n : Nat) : sem3 s 0 (2 ^ v) n = 2 * (decide (v < n) && s v).toNat := by
  induction n with
  | zero => simp [sem3]
  | succ k ih =>
    simp only [sem3, coef3, Nat.testBit_two_pow, Nat.zero_testBit, ih]
    by_cases hv : v = k
    · subst hv; cases s v <;> simp
    · have h2 : decide (v < k + 1) = decide (v < k) := by
        simp only [decide_eq_decide]; omega
      simp [hv, h2]

/-- `a` without the bits of `b`. -/
def diff (a b : Nat) : Nat := a ^^^ (a &&& b)

/-- Sum of two mod-3 vectors (p1, q1) + (p2, q2), bit by bit. -/
def add3 (p1 q1 p2 q2 : Nat) : Nat × Nat :=
  (diff p1 (p2 ||| q2) ||| diff p2 (p1 ||| q1) ||| (q1 &&& q2),
   diff q1 (p2 ||| q2) ||| diff q2 (p1 ||| q1) ||| (p1 &&& p2))

theorem add3_bit (p1 q1 p2 q2 k : Nat) (h1 : (p1 &&& q1).testBit k = false) (h2 : (p2 &&& q2).testBit k = false) :
    coef3 (add3 p1 q1 p2 q2).1 (add3 p1 q1 p2 q2).2 k % 3 = (coef3 p1 q1 k + coef3 p2 q2 k) % 3 ∧
    ((add3 p1 q1 p2 q2).1 &&& (add3 p1 q1 p2 q2).2).testBit k = false := by
  simp only [add3, diff, coef3, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at h1 h2 ⊢
  revert h1 h2
  cases p1.testBit k <;> cases q1.testBit k <;> cases p2.testBit k <;> cases q2.testBit k <;> simp

/-- Disjoint at every bit below `n`. -/
def Disj (p q n : Nat) : Prop := ∀ k < n, (p &&& q).testBit k = false

theorem sem3_add3 (s : Nat → Bool) (p1 q1 p2 q2 n : Nat) (h1 : Disj p1 q1 n) (h2 : Disj p2 q2 n) :
    sem3 s (add3 p1 q1 p2 q2).1 (add3 p1 q1 p2 q2).2 n % 3 = (sem3 s p1 q1 n + sem3 s p2 q2 n) % 3 ∧
    Disj (add3 p1 q1 p2 q2).1 (add3 p1 q1 p2 q2).2 n := by
  induction n with
  | zero => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ k ih =>
    have h1' : Disj p1 q1 k := fun j hj => h1 j (Nat.lt_succ_of_lt hj)
    have h2' : Disj p2 q2 k := fun j hj => h2 j (Nat.lt_succ_of_lt hj)
    obtain ⟨ihs, ihd⟩ := ih h1' h2'
    obtain ⟨hb, hd⟩ := add3_bit p1 q1 p2 q2 k (h1 k (Nat.lt_succ_self k)) (h2 k (Nat.lt_succ_self k))
    refine ⟨?_, ?_⟩
    · simp only [sem3]
      cases s k <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.zero_add] <;> omega
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hd
      · exact ihd j (by omega)

theorem sem3_swap (s : Nat → Bool) (p q n : Nat) : sem3 s q p n % 3 = (2 * sem3 s p q n) % 3 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sem3, coef3]
    cases s k <;> cases p.testBit k <;> cases q.testBit k <;> simp <;> omega

theorem sem2_congr (s t : Nat → Bool) (m n : Nat) (h : ∀ v < n, m.testBit v = true → s v = t v) :
    sem2 s m n = sem2 t m n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sem2]
    rw [ih (fun v hv hb => h v (Nat.lt_succ_of_lt hv) hb)]
    by_cases hb : m.testBit k = true
    · rw [h k (Nat.lt_succ_self k) hb]
    · simp at hb; simp [hb]

theorem sem3_congr (s t : Nat → Bool) (p q n : Nat)
    (h : ∀ v < n, (p.testBit v || q.testBit v) = true → s v = t v) : sem3 s p q n = sem3 t p q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sem3]
    rw [ih (fun v hv hb => h v (Nat.lt_succ_of_lt hv) hb)]
    by_cases hb : (p.testBit k || q.testBit k) = true
    · rw [h k (Nat.lt_succ_self k) hb]
    · simp at hb; simp [coef3, hb.1, hb.2]

theorem isContra_false (n : Nat) (s : Nat → Bool) (f : Fact) (hc : f.isContra = true) : ¬ f.holds n s := by
  cases f with
  | two m b =>
    simp only [Fact.isContra, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp [Fact.holds, sem2_zero]
  | three p q r =>
    simp only [Fact.isContra, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hr⟩ := hc
    simp only [Fact.holds, sem3_zero, Nat.zero_mod]
    omega
  | bot => simp [Fact.holds]

/-! ## Rows -/

def lit (s : Nat → Bool) (l : Lit) : Bool := s l.1 == l.2

theorem exactOne_iff (s : Nat → Bool) (r : Triple) :
    OneInThree.ExactOne s r ↔ (lit s r.1).toNat + (lit s r.2.1).toNat + (lit s r.2.2).toNat = 1 := Iff.rfl

def exactOneB (s : Nat → Bool) (r : Triple) : Bool :=
  (lit s r.1).toNat + (lit s r.2.1).toNat + (lit s r.2.2).toNat == 1

/-- The row's mod-2 equation: its literals xor to 1. -/
def parityFact (r : Triple) : Fact :=
  .two (2 ^ r.1.1 ^^^ 2 ^ r.2.1.1 ^^^ 2 ^ r.2.2.1) (((true != !r.1.2) != !r.2.1.2) != !r.2.2.2)

/-- A literal as a mod-3 vector: x (coefficient 1) or, negated, −x (coefficient 2). -/
def litVec (l : Lit) : Nat × Nat := if l.2 then (2 ^ l.1, 0) else (0, 2 ^ l.1)

/-- The row's mod-3 equation: its literals sum to 1, with a negated literal as 1 − x. -/
def mod3Fact (r : Triple) : Fact :=
  let a := litVec r.1
  let b := litVec r.2.1
  let c := litVec r.2.2
  let ab := add3 a.1 a.2 b.1 b.2
  let abc := add3 ab.1 ab.2 c.1 c.2
  .three abc.1 abc.2 ((1 + 2 * ((!r.1.2).toNat + (!r.2.1.2).toNat + (!r.2.2.2).toNat)) % 3)

theorem parity_bool (x y z a b c : Bool) (h : (x == a).toNat + (y == b).toNat + (z == c).toNat = 1) :
    ((x != y) != z) = (((true != !a) != !b) != !c) := by
  revert h; cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> decide

theorem parityFact_holds (n : Nat) (s : Nat → Bool) (r : Triple)
    (hn : r.1.1 < n ∧ r.2.1.1 < n ∧ r.2.2.1 < n) (h : OneInThree.ExactOne s r) : (parityFact r).holds n s := by
  obtain ⟨ha, hb, hc⟩ := hn
  simp only [parityFact, Fact.holds, sem2_xor, sem2_pow, ha, hb, hc, decide_true, Bool.true_and]
  exact parity_bool _ _ _ _ _ _ h

theorem litVec_disj (l : Lit) (n : Nat) : Disj (litVec l).1 (litVec l).2 n := by
  intro k _
  unfold litVec
  split <;> simp

theorem litVec_sem (s : Nat → Bool) (l : Lit) (n : Nat) (hl : l.1 < n) :
    sem3 s (litVec l).1 (litVec l).2 n = (if l.2 then 1 else 2) * (s l.1).toNat := by
  unfold litVec
  split
  · simp [sem3_pow_p, hl]
  · simp [sem3_pow_q, hl]

theorem mod3_nat (x y z a b c : Bool) (h : (x == a).toNat + (y == b).toNat + (z == c).toNat = 1) :
    ((if a then 1 else 2) * x.toNat + (if b then 1 else 2) * y.toNat + (if c then 1 else 2) * z.toNat) % 3 =
      ((1 + 2 * ((!a).toNat + (!b).toNat + (!c).toNat)) % 3) % 3 := by
  revert h; cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> decide

theorem mod3Fact_holds (n : Nat) (s : Nat → Bool) (r : Triple)
    (hn : r.1.1 < n ∧ r.2.1.1 < n ∧ r.2.2.1 < n) (h : OneInThree.ExactOne s r) : (mod3Fact r).holds n s := by
  obtain ⟨ha, hb, hc⟩ := hn
  simp only [mod3Fact, Fact.holds]
  have dA := litVec_disj r.1 n
  have dB := litVec_disj r.2.1 n
  have dC := litVec_disj r.2.2 n
  obtain ⟨sab, dab⟩ := sem3_add3 s (litVec r.1).1 (litVec r.1).2 (litVec r.2.1).1 (litVec r.2.1).2 n dA dB
  obtain ⟨sabc, _⟩ := sem3_add3 s _ _ (litVec r.2.2).1 (litVec r.2.2).2 n dab dC
  rw [sabc]
  rw [Nat.add_mod, sab, ← Nat.add_mod, litVec_sem s _ n ha, litVec_sem s _ n hb, litVec_sem s _ n hc]
  exact mod3_nat _ _ _ _ _ _ h

/-! ## Steps and the checker -/

inductive Step where
  | parity (row : Nat)
  | mod3 (row : Nat)
  | comb2 (ids : List Nat)
  /-- each id with `true` when the fact is taken twice -/
  | comb3 (ids : List (Nat × Bool))
  | table (vs : List Nat) (prem : List Nat) (rows : List Nat) (res : Fact)
  | split (v : Nat) (left right : List Step) (res : List Fact)
deriving Repr, Inhabited

def rowIn (n : Nat) (r : Triple) : Bool := r.1.1 < n && r.2.1.1 < n && r.2.2.1 < n

def comb2 (facts : Array Fact) : List Nat → Option (Nat × Bool)
  | [] => some (0, false)
  | id :: ids =>
    match facts[id]?, comb2 facts ids with
    | some (.two m b), some (m', b') => some (m ^^^ m', b != b')
    | _, _ => none

/-- Disjoint bitsets (as a check). -/
def disjB (p q : Nat) : Bool := p &&& q == 0

def comb3 (facts : Array Fact) : List (Nat × Bool) → Option (Nat × Nat × Nat)
  | [] => some (0, 0, 0)
  | (id, twice) :: ids =>
    match facts[id]?, comb3 facts ids with
    | some (.three p q r), some (p', q', r') =>
      if disjB p q && disjB p' q' then
        if twice then some ((add3 q p p' q').1, (add3 q p p' q').2, 2 * r + r')
        else some ((add3 p q p' q').1, (add3 p q p' q').2, r + r')
      else none
    | _, _ => none

/-- All lists of `k` booleans. -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBools k).flatMap fun bs => [false :: bs, true :: bs]

/-- The assignment that gives `vs[i]` the value `bs[i]`, and false elsewhere. -/
def assign (vs : List Nat) (bs : List Bool) (v : Nat) : Bool := ((vs.zip bs).lookup v).getD false

/-- The bitset of `vs`. -/
def maskOf (vs : List Nat) : Nat := vs.foldr (fun v m => 2 ^ v ||| m) 0

def Fact.within (V : Nat) : Fact → Bool
  | .two m _ => m ||| V == V
  | .three p q _ => (p ||| q) ||| V == V
  | .bot => true

def rowWithin (V : Nat) (r : Triple) : Bool := V.testBit r.1.1 && V.testBit r.2.1.1 && V.testBit r.2.2.1

def premOk (n : Nat) (facts : Array Fact) (rows : List Triple) (V : Nat) (prem rs : List Nat) : Bool :=
  (prem.all fun id => match facts[id]? with | some f => f.within V | none => false) &&
  (rs.all fun i => match rows[i]? with | some r => rowWithin V r && rowIn n r | none => false)

def premHold (n : Nat) (facts : Array Fact) (rows : List Triple) (a : Nat → Bool) (prem rs : List Nat) : Bool :=
  (prem.all fun id => match facts[id]? with | some f => f.check n a | none => false) &&
  (rs.all fun i => match rows[i]? with | some r => exactOneB a r | none => false)

def tableOk (n : Nat) (facts : Array Fact) (rows : List Triple) (vs prem rs : List Nat) (res : Fact) : Bool :=
  vs.length ≤ 8 && vs.all (· < n) && premOk n facts rows (maskOf vs) prem rs && res.within (maskOf vs) &&
  (allBools vs.length).all fun bs =>
    !(premHold n facts rows (assign vs bs) prem rs) || res.check n (assign vs bs)

def simple (n : Nat) (rows : List Triple) (facts : Array Fact) : Step → Option Fact
  | .parity i => match rows[i]? with
    | some r => if rowIn n r then some (parityFact r) else none
    | none => none
  | .mod3 i => match rows[i]? with
    | some r => if rowIn n r then some (mod3Fact r) else none
    | none => none
  | .comb2 ids => (comb2 facts ids).map fun mb => .two mb.1 mb.2
  | .comb3 ids => (comb3 facts ids).map fun t => .three t.1 t.2.1 t.2.2
  | .table vs prem rs res => if tableOk n facts rows vs prem rs res then some res else none
  | .split .. => none

/-- A side of a split proves `f` if it reached a contradiction or derived `f`. -/
def sideProves (side : Array Fact) (f : Fact) : Bool := side.toList.any Fact.isContra || side.toList.contains f

def run (n : Nat) (rows : List Triple) (facts : Array Fact) : List Step → Option (Array Fact)
  | [] => some facts
  | st :: rest =>
    match st with
    | .split v l r res =>
      if v < n then
        match run n rows (facts.push (.two (2 ^ v) false)) l, run n rows (facts.push (.two (2 ^ v) true)) r with
        | some fl, some fr =>
          if res.all (fun f => sideProves fl f && sideProves fr f) then run n rows (facts ++ res.toArray) rest
          else none
        | _, _ => none
      else none
    | st => (simple n rows facts st).bind fun f => run n rows (facts.push f) rest
termination_by steps => sizeOf steps

/-- The largest variable index in the rows, plus one. -/
def bound (rows : List Triple) : Nat := rows.foldr (fun r m => max m (max r.1.1 (max r.2.1.1 r.2.2.1) + 1)) 0

def refutes (rows : List Triple) (cert : List Step) : Bool :=
  match run (bound rows) rows #[] cert with
  | some facts => facts.toList.any Fact.isContra
  | none => false

/-! ## Soundness -/

theorem mem_of_get? {facts : Array Fact} {i : Nat} {f : Fact} (h : facts[i]? = some f) : f ∈ facts := by
  rw [Array.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact Array.getElem_mem hi

theorem comb2_sound (n : Nat) (s : Nat → Bool) (facts : Array Fact) (hf : ∀ f ∈ facts, f.holds n s) :
    ∀ (ids : List Nat) (m : Nat) (b : Bool), comb2 facts ids = some (m, b) → sem2 s m n = b := by
  intro ids
  induction ids with
  | nil =>
    intro m b h
    simp only [comb2, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact sem2_zero s n
  | cons id ids ih =>
    intro m b h
    unfold comb2 at h
    cases h1 : facts[id]? with
    | none => cases h2 : comb2 facts ids <;> simp [h1, h2] at h
    | some f =>
      cases f with
      | two m1 b1 =>
        cases h2 : comb2 facts ids with
        | none => simp [h1, h2] at h
        | some mb =>
          obtain ⟨m2, b2⟩ := mb
          simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hm1 : (Fact.two m1 b1).holds n s := hf _ (mem_of_get? h1)
          simp only [Fact.holds] at hm1
          rw [sem2_xor, hm1, ih m2 b2 h2]
      | three _ _ _ => cases h2 : comb2 facts ids <;> simp [h1, h2] at h
      | bot => cases h2 : comb2 facts ids <;> simp [h1, h2] at h

theorem disj_of_disjB {p q : Nat} (h : disjB p q = true) (n : Nat) : Disj p q n := by
  intro k _
  simp only [disjB, beq_iff_eq] at h
  rw [h]; exact Nat.zero_testBit k

theorem comb3_sound (n : Nat) (s : Nat → Bool) (facts : Array Fact) (hf : ∀ f ∈ facts, f.holds n s) :
    ∀ (ids : List (Nat × Bool)) (p q r : Nat), comb3 facts ids = some (p, q, r) → sem3 s p q n % 3 = r % 3 := by
  intro ids
  induction ids with
  | nil =>
    intro p q r h
    simp only [comb3, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [sem3_zero]
  | cons e ids ih =>
    obtain ⟨id, twice⟩ := e
    intro p q r h
    unfold comb3 at h
    cases h1 : facts[id]? with
    | none => cases h2 : comb3 facts ids <;> simp [h1, h2] at h
    | some f =>
      cases f with
      | three p0 q0 r0 =>
        cases h2 : comb3 facts ids with
        | none => simp [h1, h2] at h
        | some t =>
          obtain ⟨p', q', r'⟩ := t
          have hm0 : (Fact.three p0 q0 r0).holds n s := hf _ (mem_of_get? h1)
          simp only [Fact.holds] at hm0
          have hrec := ih p' q' r' h2
          simp only [h1, h2] at h
          by_cases hd : (disjB p0 q0 && disjB p' q') = true
          · rw [if_pos hd] at h
            simp only [Bool.and_eq_true] at hd
            have d0 := disj_of_disjB hd.1 n
            have d' := disj_of_disjB hd.2 n
            cases twice with
            | true =>
              simp only [if_true, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have d0s : Disj q0 p0 n := by
                intro k hk; have := d0 k hk; simp only [Nat.testBit_and] at this ⊢; rw [Bool.and_comm]; exact this
              obtain ⟨hs, _⟩ := sem3_add3 s q0 p0 p' q' n d0s d'
              have hsw := sem3_swap s p0 q0 n
              rw [hs]
              omega
            | false =>
              simp only [Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨hs, _⟩ := sem3_add3 s p0 q0 p' q' n d0 d'
              rw [hs]
              omega
          · rw [if_neg hd] at h; simp at h
      | two _ _ => cases h2 : comb3 facts ids <;> simp [h1, h2] at h
      | bot => cases h2 : comb3 facts ids <;> simp [h1, h2] at h

theorem mem_allBools : ∀ bs : List Bool, bs ∈ allBools bs.length
  | [] => by simp [allBools]
  | b :: bs => by
    simp only [allBools, List.length_cons, List.mem_flatMap]
    exact ⟨bs, mem_allBools bs, by cases b <;> simp⟩

theorem assign_map (s : Nat → Bool) : ∀ (vs : List Nat) (v : Nat), v ∈ vs → assign vs (vs.map s) v = s v
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: vs, v, h => by
    unfold assign
    show ((List.lookup v ((a, s a) :: vs.zip (vs.map s))).getD false) = s v
    by_cases hva : v = a
    · subst hva; simp [List.lookup]
    · have hv : v ∈ vs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hva
        · exact h
      have := assign_map s vs v hv
      unfold assign at this
      simp only [List.lookup, beq_false_of_ne hva]
      exact this

theorem testBit_maskOf (vs : List Nat) (v : Nat) : (maskOf vs).testBit v = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [maskOf]
  | cons a vs ih =>
    simp only [maskOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons, decide_eq_true_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem within_bit {m V v : Nat} (h : (m ||| V == V) = true) (hb : m.testBit v = true) : V.testBit v = true := by
  simp only [beq_iff_eq] at h
  have := congrArg (fun x => x.testBit v) h
  simp only [Nat.testBit_or, hb, Bool.true_or] at this
  exact this.symm

/-- A fact within the variables `vs` means the same under any two assignments that agree on `vs`. -/
theorem holds_congr (n : Nat) (s t : Nat → Bool) (vs : List Nat) (f : Fact)
    (hw : f.within (maskOf vs) = true) (hst : ∀ v ∈ vs, s v = t v) : f.holds n s ↔ f.holds n t := by
  cases f with
  | two m b =>
    simp only [Fact.holds]
    rw [sem2_congr s t m n (fun v _ hb => hst v ((testBit_maskOf vs v).mp (within_bit hw hb)))]
  | three p q r =>
    simp only [Fact.holds]
    rw [sem3_congr s t p q n (fun v _ hb => by
      apply hst v
      apply (testBit_maskOf vs v).mp
      apply within_bit hw
      simp only [Nat.testBit_or]; exact hb)]
  | bot => exact Iff.rfl

theorem exactOne_congr (s t : Nat → Bool) (vs : List Nat) (r : Triple)
    (hw : rowWithin (maskOf vs) r = true) (hst : ∀ v ∈ vs, s v = t v) :
    OneInThree.ExactOne s r ↔ exactOneB t r = true := by
  simp only [rowWithin, Bool.and_eq_true] at hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  rw [exactOne_iff]
  simp only [exactOneB, beq_iff_eq, lit]
  rw [hst _ ((testBit_maskOf vs _).mp h1), hst _ ((testBit_maskOf vs _).mp h2), hst _ ((testBit_maskOf vs _).mp h3)]

theorem table_sound (n : Nat) (s : Nat → Bool) (facts : Array Fact) (rows : List Triple)
    (hrows : ∀ r ∈ rows, OneInThree.ExactOne s r) (hf : ∀ f ∈ facts, f.holds n s)
    (vs prem rs : List Nat) (res : Fact) (h : tableOk n facts rows vs prem rs res = true) : res.holds n s := by
  simp only [tableOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_, _⟩, hprem⟩, hres⟩, hall⟩ := h
  let a := assign vs (vs.map s)
  have hsa : ∀ v ∈ vs, s v = a v := fun v hv => (assign_map s vs v hv).symm
  simp only [premOk, Bool.and_eq_true, List.all_eq_true] at hprem
  obtain ⟨hpf, hpr⟩ := hprem
  have hhold : premHold n facts rows a prem rs = true := by
    simp only [premHold, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun id hid => ?_, fun i hi => ?_⟩
    · have hw := hpf id hid
      cases h1 : facts[id]? with
      | none => simp [h1] at hw
      | some f =>
        simp only [h1] at hw ⊢
        rw [Fact.check_iff, ← holds_congr n s a vs f hw hsa]
        exact hf f (mem_of_get? h1)
    · have hw := hpr i hi
      cases h1 : rows[i]? with
      | none => simp [h1] at hw
      | some r =>
        simp only [h1, Bool.and_eq_true] at hw ⊢
        exact (exactOne_congr s a vs r hw.1 hsa).mp (hrows r (List.mem_of_getElem? h1))
  have hbs : vs.map s ∈ allBools vs.length := by
    have := mem_allBools (vs.map s); rwa [List.length_map] at this
  have hc := hall (vs.map s) hbs
  rw [hhold, Bool.not_true, Bool.false_or, Fact.check_iff] at hc
  exact (holds_congr n s a vs res hres hsa).mpr hc

theorem simple_sound (n : Nat) (s : Nat → Bool) (facts : Array Fact) (rows : List Triple)
    (hrows : ∀ r ∈ rows, OneInThree.ExactOne s r) (hf : ∀ f ∈ facts, f.holds n s)
    (st : Step) (f : Fact) (h : simple n rows facts st = some f) : f.holds n s := by
  cases st with
  | parity i =>
    simp only [simple] at h
    cases h1 : rows[i]? with
    | none => simp [h1] at h
    | some r =>
      simp only [h1] at h
      by_cases hr : rowIn n r = true
      · rw [if_pos hr, Option.some.injEq] at h
        subst h
        simp only [rowIn, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact parityFact_holds n s r ⟨hr.1.1, hr.1.2, hr.2⟩ (hrows r (List.mem_of_getElem? h1))
      · rw [if_neg hr] at h; simp at h
  | mod3 i =>
    simp only [simple] at h
    cases h1 : rows[i]? with
    | none => simp [h1] at h
    | some r =>
      simp only [h1] at h
      by_cases hr : rowIn n r = true
      · rw [if_pos hr, Option.some.injEq] at h
        subst h
        simp only [rowIn, Bool.and_eq_true, decide_eq_true_eq] at hr
        exact mod3Fact_holds n s r ⟨hr.1.1, hr.1.2, hr.2⟩ (hrows r (List.mem_of_getElem? h1))
      · rw [if_neg hr] at h; simp at h
  | comb2 ids =>
    simp only [simple] at h
    cases h1 : comb2 facts ids with
    | none => simp [h1] at h
    | some mb =>
      simp only [h1, Option.map_some, Option.some.injEq] at h
      subst h
      exact comb2_sound n s facts hf ids mb.1 mb.2 h1
  | comb3 ids =>
    simp only [simple] at h
    cases h1 : comb3 facts ids with
    | none => simp [h1] at h
    | some t =>
      simp only [h1, Option.map_some, Option.some.injEq] at h
      subst h
      exact comb3_sound n s facts hf ids t.1 t.2.1 t.2.2 h1
  | table vs prem rs res =>
    simp only [simple] at h
    by_cases ht : tableOk n facts rows vs prem rs res = true
    · rw [if_pos ht, Option.some.injEq] at h
      subst h
      exact table_sound n s facts rows hrows hf vs prem rs res ht
    · rw [if_neg ht] at h; simp at h
  | split _ _ _ _ => simp [simple] at h

theorem sideProves_holds (n : Nat) (s : Nat → Bool) (side : Array Fact) (hs : ∀ g ∈ side, g.holds n s)
    (f : Fact) (h : sideProves side f = true) : f.holds n s := by
  simp only [sideProves, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at h
  rcases h with ⟨g, hg, hc⟩ | hm
  · exact absurd (hs g (Array.mem_toList_iff.mp hg)) (isContra_false n s g hc)
  · exact hs f (Array.mem_toList_iff.mp hm)

theorem run_sound (n : Nat) (rows : List Triple) (s : Nat → Bool) (hrows : ∀ r ∈ rows, OneInThree.ExactOne s r) :
    ∀ (k : Nat) (facts : Array Fact) (steps : List Step) (out : Array Fact), sizeOf steps < k →
      (∀ f ∈ facts, f.holds n s) → run n rows facts steps = some out → ∀ f ∈ out, f.holds n s := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro facts steps out hk hf hrun
    cases steps with
    | nil =>
      simp only [run, Option.some.injEq] at hrun
      subst hrun; exact hf
    | cons st rest =>
      have hrest : sizeOf rest < k := by simp at hk; omega
      have step : ∀ st' : Step, ((simple n rows facts st').bind fun f => run n rows (facts.push f) rest) = some out →
          ∀ f ∈ out, f.holds n s := by
        intro st' h'
        cases h1 : simple n rows facts st' with
        | none => simp [h1] at h'
        | some f0 =>
          simp only [h1, Option.bind_some] at h'
          apply ih (facts.push f0) rest out hrest _ h'
          intro g hg
          rcases Array.mem_push.mp hg with hg | hg
          · exact hf g hg
          · rw [hg]; exact simple_sound n s facts rows hrows hf st' f0 h1
      cases st with
      | split v l r res =>
        have hl : sizeOf l < k := by simp at hk; omega
        have hr : sizeOf r < k := by simp at hk; omega
        simp only [run] at hrun
        by_cases hv : v < n
        · rw [if_pos hv] at hrun
          cases h1 : run n rows (facts.push (.two (2 ^ v) false)) l with
          | none => simp [h1] at hrun
          | some fl =>
            cases h2 : run n rows (facts.push (.two (2 ^ v) true)) r with
            | none => simp [h1, h2] at hrun
            | some fr =>
              simp only [h1, h2] at hrun
              by_cases hres : (res.all fun f => sideProves fl f && sideProves fr f) = true
              · rw [if_pos hres] at hrun
                apply ih (facts ++ res.toArray) rest out hrest _ hrun
                intro f hfm
                rcases Array.mem_append.mp hfm with hfm | hfm
                · exact hf f hfm
                · have hfr : f ∈ res := by simpa using hfm
                  have hsp := (List.all_eq_true.mp hres) f hfr
                  simp only [Bool.and_eq_true] at hsp
                  cases hsv : s v with
                  | false =>
                    have hl' := ih (facts.push (.two (2 ^ v) false)) l fl hl (by
                      intro g hg
                      rcases Array.mem_push.mp hg with hg | hg
                      · exact hf g hg
                      · subst hg; simp [Fact.holds, sem2_pow, hv, hsv]) h1
                    exact sideProves_holds n s fl hl' f hsp.1
                  | true =>
                    have hr' := ih (facts.push (.two (2 ^ v) true)) r fr hr (by
                      intro g hg
                      rcases Array.mem_push.mp hg with hg | hg
                      · exact hf g hg
                      · subst hg; simp [Fact.holds, sem2_pow, hv, hsv]) h2
                    exact sideProves_holds n s fr hr' f hsp.2
              · rw [if_neg hres] at hrun; simp at hrun
        · rw [if_neg hv] at hrun; simp at hrun
      | parity i => simp only [run] at hrun; exact step _ hrun
      | mod3 i => simp only [run] at hrun; exact step _ hrun
      | comb2 ids => simp only [run] at hrun; exact step _ hrun
      | comb3 ids => simp only [run] at hrun; exact step _ hrun
      | table vs prem rs res => simp only [run] at hrun; exact step _ hrun

/-- Every formula, every certificate: if the checker accepts, the rows have no solution. -/
theorem refutes_sound (rows : List Triple) (cert : List Step) (h : refutes rows cert = true) :
    ¬ OneInThree.Satisfiable rows := by
  rintro ⟨s, hs⟩
  unfold refutes at h
  cases hr : run (bound rows) rows #[] cert with
  | none => simp [hr] at h
  | some facts =>
    simp only [hr, List.any_eq_true] at h
    obtain ⟨f, hfm, hc⟩ := h
    have hall := run_sound (bound rows) rows s hs (sizeOf cert + 1) #[] cert facts (Nat.lt_succ_self _)
      (by simp) hr
    exact isContra_false _ _ f hc (hall f (Array.mem_toList_iff.mp hfm))

/-! ## Satisfiable answers -/

/-- Every row has exactly one true literal under `x` (false beyond its end). -/
def checkModel (rows : List Triple) (x : Array Bool) : Bool :=
  rows.all fun r => exactOneB (fun v => x.getD v false) r

theorem checkModel_sound (rows : List Triple) (x : Array Bool) (h : checkModel rows x = true) :
    OneInThree.Satisfiable rows :=
  ⟨fun v => x.getD v false, fun row hrow => by
    have := List.all_eq_true.mp h row hrow
    simp only [exactOneB, beq_iff_eq] at this
    exact (exactOne_iff _ row).mpr this⟩

end Cert
