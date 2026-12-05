import GuardedPooling.OneInThree

/-!
# Hybrid: contraction-guided search

The algebraic contraction, combined with Wilf-style backtracking that branches only
when the algebra is stuck and feeds every choice back into the algebra.

The contraction keeps one parity equation per exactly-one row (the three literals xor
to 1), in reduced row echelon form over GF(2). The only thing a parity equation leaves
out is "not all three true", and that part disappears as soon as one literal of the
row has a known value:

* a literal known true:  the other two literals are false (two linear equations);
* a literal known false: the other two literals xor to 1 (one linear equation).

The closed loop turns rows into exact linear equations as values become known, and
Gaussian elimination carries each one through the whole system. Once every row is
linear, the system is exact and the algebra decides the formula. The search branches
only to make rows linear.
-/

open GuardedPooling

namespace Hybrid

abbrev Triple := OneInThree.Triple

/-- A linear equation over GF(2): bit v of `mask` is set when variable v occurs. -/
structure Eqn where
  mask : Nat
  rhs : Bool
deriving Inhabited

def neg (l : Lit) : Bool := !l.2
def bit (l : Lit) : Nat := 1 <<< l.1

/-- "literal `l` has value `b`". -/
def litIs (l : Lit) (b : Bool) : Eqn := ⟨bit l, b != neg l⟩

/-- The row's parity equation: its three literals xor to 1. -/
def rowParity (r : Triple) : Eqn :=
  ⟨bit r.1 ^^^ bit r.2.1 ^^^ bit r.2.2, ((true != neg r.1) != neg r.2.1) != neg r.2.2⟩

/-- "exactly one of `a`, `b`", which is "`a` xor `b` = 1". -/
def xorOne (a b : Lit) : Eqn := ⟨bit a ^^^ bit b, (true != neg a) != neg b⟩

structure Formula where
  rows : Array Triple
  occ : Array (Array Nat)
  n : Nat

def mkFormula (rows : List Triple) : Formula := Id.run do
  let rs := rows.toArray
  let n := rs.foldl (fun m r => max m (max r.1.1 (max r.2.1.1 r.2.2.1) + 1)) 0
  let mut occ : Array (Array Nat) := (List.replicate n #[]).toArray
  for i in [0:rs.size] do
    let r := rs[i]!
    for v in [r.1.1, r.2.1.1, r.2.2.1].eraseDups do
      occ := occ.modify v (·.push i)
  return ⟨rs, occ, n⟩

/-- Search state: the echelon form (each pivot occurs in its own row only), known
values, and which rows are already linear. -/
structure St where
  eqs : Array Eqn
  pivots : Array Nat
  val : Array (Option Bool)
  done : Array Bool
deriving Inhabited

def litVal (val : Array (Option Bool)) (l : Lit) : Option Bool :=
  (val.getD l.1 none).map (· != neg l)

/-- Add one equation to the echelon form. `none` means a contradiction (0 = 1).
Also returns the variables whose values just became known, and the row operations used. -/
def addEq (st : St) (e0 : Eqn) : Option (St × Array Nat) × Nat := Id.run do
  let mut m := e0.mask
  let mut r := e0.rhs
  let mut w := st.eqs.size
  for i in [0:st.eqs.size] do
    if m.testBit st.pivots[i]! then
      m := m ^^^ st.eqs[i]!.mask
      r := r != st.eqs[i]!.rhs
      w := w + 1
  if m == 0 then
    return (if r then none else some (st, #[]), w)
  let q := Nat.log2 m
  let mut eqs := st.eqs
  let mut val := st.val
  let mut newly : Array Nat := #[]
  for i in [0:eqs.size] do
    let row := eqs[i]!
    if row.mask.testBit q then
      let m2 := row.mask ^^^ m
      let r2 := row.rhs != r
      eqs := eqs.set! i ⟨m2, r2⟩
      w := w + 1
      if (m2 &&& (m2 - 1)) == 0 then
        let v := st.pivots[i]!
        val := val.set! v (some r2)
        newly := newly.push v
  if (m &&& (m - 1)) == 0 then
    val := val.set! q (some r)
    newly := newly.push q
  return (some ({ st with eqs := eqs.push ⟨m, r⟩, pivots := st.pivots.push q, val := val }, newly), w)

/-- The linear equations a row gives once its literal at position `k` is known to be `b`. -/
def rowRule (r : Triple) (k : Nat) (b : Bool) : List Eqn :=
  let ls := #[r.1, r.2.1, r.2.2]
  let others := ((List.range 3).filter (· != k)).map (fun j => ls[j]!)
  if b then others.map (litIs · false)
  else match others with
    | [a, c] => [xorOne a c]
    | _ => []

/-- Add equations and run the closed loop until nothing changes. `none` on a
contradiction. Also returns the row operations used. -/
def propagate (F : Formula) (st0 : St) (start : Array Eqn) : Option St × Nat := Id.run do
  let mut st := st0
  let mut queue := start
  let mut qi := 0
  let mut work := 0
  while qi < queue.size do
    let e := queue[qi]!
    qi := qi + 1
    let (res, w) := addEq st e
    work := work + w
    match res with
    | none => return (none, work)
    | some (st', newly) =>
      st := st'
      for v in newly do
        for ri in F.occ[v]! do
          if !st.done[ri]! then
            let r := F.rows[ri]!
            let ls := #[r.1, r.2.1, r.2.2]
            let mut k := 0
            for j in [0:3] do
              if ls[j]!.1 == v then k := j
            match litVal st.val ls[k]! with
            | some b =>
              queue := queue ++ (rowRule r k b).toArray
              st := { st with done := st.done.set! ri true }
            | none => pure ()
  return (some st, work)

/-- Branching choice: the variable in the most rows that are not yet linear, with the
value that makes most of its literals there false. `none` when every row is linear. -/
def pickVar (F : Formula) (st : St) : Option (Nat × Bool) := Id.run do
  let mut pos : Array Nat := (List.replicate F.n 0).toArray
  let mut negc : Array Nat := (List.replicate F.n 0).toArray
  let mut any := false
  for ri in [0:F.rows.size] do
    if !st.done[ri]! then
      any := true
      let r := F.rows[ri]!
      for l in [r.1, r.2.1, r.2.2] do
        if (st.val.getD l.1 none).isNone then
          if l.2 then pos := pos.modify l.1 (· + 1) else negc := negc.modify l.1 (· + 1)
  if !any then return none
  let mut best := 0
  let mut bestScore := 0
  for v in [0:F.n] do
    let s := pos[v]! + negc[v]!
    if s > bestScore then
      best := v
      bestScore := s
  return some (best, decide (negc[best]! > pos[best]!))

/-- Every row is linear: the system is exact. Free variables 0, pivots from their rows. -/
def solution (F : Formula) (st : St) : Array Bool := Id.run do
  let mut x : Array Bool := (List.replicate F.n false).toArray
  for i in [0:st.eqs.size] do
    x := x.set! st.pivots[i]! st.eqs[i]!.rhs
  return x

/-- The point of the current solution space where each free variable v is `freeVal v`. -/
def pointAt (F : Formula) (st : St) (freeVal : Nat → Bool) : Array Bool := Id.run do
  let mut x : Array Bool := ((List.range F.n).map freeVal).toArray
  for i in [0:st.eqs.size] do
    let row := st.eqs[i]!
    let p := st.pivots[i]!
    let mut b := row.rhs
    let mut m := row.mask ^^^ (1 <<< p)
    while m != 0 do
      let v := Nat.log2 m
      b := b != freeVal v
      m := m ^^^ (1 <<< v)
    x := x.set! p b
  return x

def litTrue (x : Array Bool) (l : Lit) : Bool := x.getD l.1 false == l.2

def modelOk (F : Formula) (x : Array Bool) : Bool :=
  F.rows.all fun r => (litTrue x r.1).toNat + (litTrue x r.2.1).toNat + (litTrue x r.2.2).toNat == 1

structure Stats where
  decisions : Nat := 0
  conflicts : Nat := 0
  work : Nat := 0
  maxDepth : Nat := 0
  gaveUp : Bool := false
  /-- branch points cut off by the node check (for example degree 2) -/
  pruned : Nat := 0

/-- The values known in a search state. -/
def fixedOf (st : St) : Array (Nat × Bool) := Id.run do
  let mut out : Array (Nat × Bool) := #[]
  for v in [0:st.val.size] do
    if let some b := st.val[v]! then out := out.push (v, b)
  return out

/-- `check`: an optional extra refutation test run before each branch, given the known values. -/
partial def go (F : Formula) (st : St) (depth : Nat) (s : Stats) (budget : Nat)
    (check : Option (Array (Nat × Bool) → Bool) := none) : Option (Array Bool) × Stats :=
  let s := { s with maxDepth := max s.maxDepth depth }
  match pickVar F st with
  | none => (some (solution F st), s)
  | some (v, first) =>
    -- the simplest points of the solution space first: free variables all 0, or all 1
    let x0 := solution F st
    if modelOk F x0 then (some x0, s) else
    let x1 := pointAt F st (fun _ => true)
    if modelOk F x1 then (some x1, s) else
    let refuted := match check with
      | some f => f (fixedOf st)
      | none => false
    if refuted then (none, { s with pruned := s.pruned + 1 }) else
    if s.decisions ≥ budget then (none, { s with gaveUp := true }) else
    let s := { s with decisions := s.decisions + 1 }
    let attempt (b : Bool) (s : Stats) : Option (Array Bool) × Stats :=
      let (res, w) := propagate F st #[⟨1 <<< v, b⟩]
      let s := { s with work := s.work + w }
      match res with
      | none => (none, { s with conflicts := s.conflicts + 1 })
      | some st' => go F st' (depth + 1) s budget check
    match attempt first s with
    | (some x, s) => (some x, s)
    | (none, s) => if s.gaveUp then (none, s) else attempt (!first) s

structure Result where
  status : String
  stats : Stats
  /-- free parameters the contraction leaves at the root: variables used minus rank -/
  rootFree : Nat
  modelOk : Bool

/-- `extra`: further linear equations implied by the formula (for example from the
degree-2 contraction), added to the parity equations at the start. -/
def solve (rows : List Triple) (budget : Nat) (extra : Array Eqn := #[])
    (check : Option (Array (Nat × Bool) → Bool) := none) : Result := Id.run do
  let F := mkFormula rows
  let st0 : St := ⟨#[], #[], (List.replicate F.n none).toArray, (List.replicate F.rows.size false).toArray⟩
  let used := (rows.flatMap fun r => [r.1.1, r.2.1.1, r.2.2.1]).eraseDups.length
  let (res, w) := propagate F st0 (F.rows.map rowParity ++ extra)
  match res with
  | none => return ⟨"unsat", { work := w }, 0, true⟩
  | some st =>
    let free := used - min used st.eqs.size
    -- as in the affine step's witness: also try each free variable alone set to 1
    let mut isPiv : Array Bool := (List.replicate F.n false).toArray
    for p in st.pivots do
      isPiv := isPiv.set! p true
    let freeVars := (List.range F.n).filter (fun v => !isPiv[v]! && F.occ[v]!.size > 0)
    if freeVars.any (fun j => modelOk F (pointAt F st (fun v => v == j))) then
      return ⟨"sat", { work := w }, free, true⟩
    let (x, s) := go F st 0 { work := w } budget check
    match x with
    | some sol => return ⟨"sat", s, free, modelOk F sol⟩
    | none => return ⟨if s.gaveUp then "gave-up" else "unsat", s, free, true⟩

end Hybrid
