import Hybrid

/-!
# Mod-3 + mod-2 contraction

Two algebras over the same rows, feeding each other.

* Mod 2, the original contraction: ℓa + ℓb + ℓc ≡ 1 (mod 2).
* Mod 3: ℓa + ℓb + ℓc ≡ 1 (mod 3), where a negated literal counts as 1 − x.

For 0/1 values the mod-3 equation of a row is exact: a sum of three 0/1 values is
≡ 1 (mod 3) only when it equals 1. And no "everything equal" point satisfies an
all-positive row mod 3, because 3x ≡ 0. That is the point the mod-2 contraction can't
rule out.

The two algebras share every 0/1 fact either one finds:
* a variable's value;
* "x = y" or "x = not y" between two variables.

When a mod-3 equation is down to three variables or fewer, it is checked against all
0/1 values of those variables. That can produce such facts even when the equation says
nothing mod 2.

The search is the hybrid's: it branches only to make rows linear (mod 2), and every
choice is fed to both algebras.
-/

open GuardedPooling
open Hybrid (Eqn Formula St Stats Result)

namespace Mod3

abbrev Triple := OneInThree.Triple

/-- A linear equation mod 3: bit v of `p` (of `n`) set when x_v has coefficient 1 (2). -/
structure Row3 where
  p : Nat
  n : Nat
  r : Nat
deriving Inhabited

def diff (a b : Nat) : Nat := a ^^^ (a &&& b)

/-- Sum of two equations mod 3, position by position (bit-sliced). -/
def add3 (u v : Row3) : Row3 :=
  ⟨diff u.p (v.p ||| v.n) ||| diff v.p (u.p ||| u.n) ||| (u.n &&& v.n),
   diff u.n (v.p ||| v.n) ||| diff v.n (u.p ||| u.n) ||| (u.p &&& v.p),
   (u.r + v.r) % 3⟩

/-- The equation times 2, which is −1 mod 3. -/
def neg3 (u : Row3) : Row3 := ⟨u.n, u.p, (3 - u.r) % 3⟩

def coef (u : Row3) (q : Nat) : Nat := if u.p.testBit q then 1 else if u.n.testBit q then 2 else 0

def supp (u : Row3) : Nat := u.p ||| u.n

/-- A row's mod-3 equation: its literals sum to 1, constants moved to the right side. -/
def row3Of (r : Triple) : Row3 := Id.run do
  let mut u : Row3 := ⟨0, 0, 1⟩
  for l in [r.1, r.2.1, r.2.2] do
    if l.2 then u := add3 u ⟨1 <<< l.1, 0, 0⟩
    else u := add3 u ⟨0, 1 <<< l.1, 2⟩
  return u

structure St3 where
  base : St
  rows : Array Row3
  piv : Array Nat
deriving Inhabited

/-- Add a mod-3 equation to its echelon form (pivot coefficient 1, each pivot in its own
row only). `none`: contradiction. Also returns the rows that changed. -/
def addEq3 (st : St3) (e0 : Row3) : Option (St3 × Array Nat) × Nat := Id.run do
  let mut e := e0
  let mut w := st.rows.size
  for i in [0:st.rows.size] do
    let c := coef e st.piv[i]!
    if c != 0 then
      e := if c == 1 then add3 e (neg3 st.rows[i]!) else add3 e st.rows[i]!
      w := w + 1
  if supp e == 0 then
    return (if e.r != 0 then none else some (st, #[]), w)
  let q := Nat.log2 (supp e)
  if coef e q == 2 then e := neg3 e
  let mut rows := st.rows
  let mut changed : Array Nat := #[]
  for i in [0:rows.size] do
    let c := coef rows[i]! q
    if c != 0 then
      rows := rows.set! i (if c == 1 then add3 rows[i]! (neg3 e) else add3 rows[i]! e)
      changed := changed.push i
      w := w + 1
  changed := changed.push rows.size
  return (some ({ st with rows := rows.push e, piv := st.piv.push q }, changed), w)

/-- The variables of an equation, if there are at most three. -/
def smallSupport (u : Row3) : Option (Array Nat) := Id.run do
  let mut s := supp u
  let mut vs : Array Nat := #[]
  while s != 0 do
    if vs.size ≥ 3 then return none
    let v := Nat.log2 s
    vs := vs.push v
    s := s ^^^ (1 <<< v)
  return some vs

/-- All 0/1 consequences of a mod-3 equation over the variables `vs`: `none` when no 0/1
values satisfy it; otherwise its fixed values and equal/opposite pairs, as mod-2 equations. -/
def booleanize (u : Row3) (vs : Array Nat) : Option (Array Eqn) := Id.run do
  let k := vs.size
  let mut sols : Array Nat := #[]
  for m in [0:(1 <<< k)] do
    let mut s := 0
    for i in [0:k] do
      if m.testBit i then s := s + coef u vs[i]!
    if s % 3 == u.r then sols := sols.push m
  if sols.isEmpty then return none
  let mut out : Array Eqn := #[]
  for i in [0:k] do
    let b0 := sols[0]!.testBit i
    if sols.all (fun m => m.testBit i == b0) then out := out.push ⟨1 <<< vs[i]!, b0⟩
  for i in [0:k] do
    for j in [i+1:k] do
      let d0 := sols[0]!.testBit i != sols[0]!.testBit j
      if sols.all (fun m => (m.testBit i != m.testBit j) == d0) then
        out := out.push ⟨(1 <<< vs[i]!) ^^^ (1 <<< vs[j]!), d0⟩
  return some out

/-- A mod-2 equation over one or two variables, as the same 0/1 fact mod 3. -/
def toRow3 (e : Eqn) : Option Row3 :=
  if e.mask == 0 then none
  else
    let a := Nat.log2 e.mask
    let rest := e.mask ^^^ (1 <<< a)
    if rest == 0 then some ⟨1 <<< a, 0, if e.rhs then 1 else 0⟩
    else if (rest &&& (rest - 1)) == 0 then
      let b := Nat.log2 rest
      -- x_a = not x_b is x_a + x_b = 1; x_a = x_b is x_a − x_b = 0
      if e.rhs then some ⟨(1 <<< a) ||| (1 <<< b), 0, 1⟩ else some ⟨1 <<< a, 1 <<< b, 0⟩
    else none

/-- The mod-2 insertion of the hybrid, also returning the rows that changed. -/
def addEq2 (st : St) (e0 : Eqn) : Option (St × Array Nat × Array Nat) × Nat := Id.run do
  let mut m := e0.mask
  let mut r := e0.rhs
  let mut w := st.eqs.size
  for i in [0:st.eqs.size] do
    if m.testBit st.pivots[i]! then
      m := m ^^^ st.eqs[i]!.mask
      r := r != st.eqs[i]!.rhs
      w := w + 1
  if m == 0 then
    return (if r then none else some (st, #[], #[]), w)
  let q := Nat.log2 m
  let mut eqs := st.eqs
  let mut val := st.val
  let mut newly : Array Nat := #[]
  let mut changed : Array Nat := #[]
  for i in [0:eqs.size] do
    let row := eqs[i]!
    if row.mask.testBit q then
      let m2 := row.mask ^^^ m
      let r2 := row.rhs != r
      eqs := eqs.set! i ⟨m2, r2⟩
      changed := changed.push i
      w := w + 1
      if (m2 &&& (m2 - 1)) == 0 then
        let v := st.pivots[i]!
        val := val.set! v (some r2)
        newly := newly.push v
  if (m &&& (m - 1)) == 0 then
    val := val.set! q (some r)
    newly := newly.push q
  changed := changed.push eqs.size
  return (some ({ st with eqs := eqs.push ⟨m, r⟩, pivots := st.pivots.push q, val := val }, newly, changed), w)

/-- The closed loop over both algebras, until nothing changes. -/
def propagate3 (F : Formula) (st0 : St3) (start2 : Array Eqn) (start3 : Array Row3) :
    Option St3 × Nat := Id.run do
  let mut st := st0
  let mut q2 := start2
  let mut q3 := start3
  let mut i2 := 0
  let mut i3 := 0
  let mut work := 0
  while i2 < q2.size || i3 < q3.size do
    if i2 < q2.size then
      let e := q2[i2]!
      i2 := i2 + 1
      let (res, w) := addEq2 st.base e
      work := work + w
      match res with
      | none => return (none, work)
      | some (b, newly, changed) =>
        st := { st with base := b }
        for i in changed do
          if let some r3 := toRow3 b.eqs[i]! then q3 := q3.push r3
        for v in newly do
          for ri in F.occ[v]! do
            if !st.base.done[ri]! then
              let r := F.rows[ri]!
              let ls := #[r.1, r.2.1, r.2.2]
              let mut k := 0
              for j in [0:3] do
                if ls[j]!.1 == v then k := j
              match Hybrid.litVal st.base.val ls[k]! with
              | some bv =>
                q2 := q2 ++ (Hybrid.rowRule r k bv).toArray
                st := { st with base := { st.base with done := st.base.done.set! ri true } }
              | none => pure ()
    else
      let e := q3[i3]!
      i3 := i3 + 1
      let (res, w) := addEq3 st e
      work := work + w
      match res with
      | none => return (none, work)
      | some (st', changed) =>
        st := st'
        for i in changed do
          let row := st.rows[i]!
          if let some vs := smallSupport row then
            match booleanize row vs with
            | none => return (none, work)
            | some facts => q2 := q2 ++ facts
  return (some st, work)

/-! ## Probing stage (optional)

For each variable that still occurs in a nonlinear row, try 0 and try 1, each through the
full closed loop above:
* both sides fail: no solution from here;
* one side fails: the variable takes the other value;
* both succeed: every fact both sides agree on is kept, as a value (y = a in both) or as a
  relation to the probed variable (y = a when x = 0 and y = not a when x = 1, so y xor x = a).
Rounds repeat until the algebra stops growing. Each round is polynomial: two closed loops
per variable. -/

structure ProbeStats where
  rounds : Nat := 0
  probes : Nat := 0
  /-- values found because one side failed -/
  fixed : Nat := 0
  /-- facts both sides agreed on -/
  agreed : Nat := 0
  work : Nat := 0

/-- Unknown variables that occur in rows not yet linear. -/
def activeVars (F : Formula) (st : St3) : Array Nat := Id.run do
  let mut seen : Array Bool := (List.replicate F.n false).toArray
  let mut out : Array Nat := #[]
  for ri in [0:F.rows.size] do
    if !st.base.done[ri]! then
      let r := F.rows[ri]!
      for v in [r.1.1, r.2.1.1, r.2.2.1] do
        if !seen[v]! && (st.base.val[v]!).isNone then
          seen := seen.set! v true
          out := out.push v
  return out

def rank (st : St3) : Nat := st.base.eqs.size + st.rows.size

def probe (F : Formula) (st0 : St3) (ps0 : ProbeStats) : Option St3 × ProbeStats := Id.run do
  let mut st := st0
  let mut ps := ps0
  let mut changed := true
  while changed do
    changed := false
    ps := { ps with rounds := ps.rounds + 1 }
    for v in activeVars F st do
      if (st.base.val[v]!).isSome then continue
      ps := { ps with probes := ps.probes + 1 }
      let (r0, w0) := propagate3 F st #[⟨1 <<< v, false⟩] #[]
      let (r1, w1) := propagate3 F st #[⟨1 <<< v, true⟩] #[]
      ps := { ps with work := ps.work + w0 + w1 }
      match r0, r1 with
      | none, none => return (none, ps)
      | none, some s1 =>
        st := s1
        changed := true
        ps := { ps with fixed := ps.fixed + 1 }
      | some s0, none =>
        st := s0
        changed := true
        ps := { ps with fixed := ps.fixed + 1 }
      | some s0, some s1 =>
        let mut facts : Array Eqn := #[]
        for y in [0:F.n] do
          if y != v && (st.base.val[y]!).isNone then
            match s0.base.val[y]!, s1.base.val[y]! with
            | some a, some b =>
              facts := facts.push (if a == b then ⟨1 <<< y, a⟩ else ⟨(1 <<< y) ^^^ (1 <<< v), a⟩)
            | _, _ => pure ()
        if !facts.isEmpty then
          let before := rank st
          let (r, w) := propagate3 F st facts #[]
          ps := { ps with work := ps.work + w }
          match r with
          | none => return (none, ps)
          | some s =>
            if rank s > before then
              st := s
              changed := true
              ps := { ps with agreed := ps.agreed + (rank s - before) }
  return (some st, ps)

/-- The search. With `useProbe`, the probing stage runs before every branch. -/
partial def go3 (F : Formula) (st0 : St3) (depth : Nat) (s0 : Stats) (budget : Nat)
    (useProbe : Bool) (ps0 : ProbeStats) : Option (Array Bool) × Stats × ProbeStats :=
  let (stOpt, ps) := if useProbe then probe F st0 ps0 else (some st0, ps0)
  match stOpt with
  | none => (none, { s0 with conflicts := s0.conflicts + 1, pruned := s0.pruned + 1 }, ps)
  | some st =>
  let s := { s0 with maxDepth := max s0.maxDepth depth }
  match Hybrid.pickVar F st.base with
  | none => (some (Hybrid.solution F st.base), s, ps)
  | some (v, first) =>
    let x0 := Hybrid.solution F st.base
    if Hybrid.modelOk F x0 then (some x0, s, ps) else
    let x1 := Hybrid.pointAt F st.base (fun _ => true)
    if Hybrid.modelOk F x1 then (some x1, s, ps) else
    if s.decisions ≥ budget then (none, { s with gaveUp := true }, ps) else
    let s := { s with decisions := s.decisions + 1 }
    let attempt (b : Bool) (s : Stats) (ps : ProbeStats) : Option (Array Bool) × Stats × ProbeStats :=
      let (res, w) := propagate3 F st #[⟨1 <<< v, b⟩] #[]
      let s := { s with work := s.work + w }
      match res with
      | none => (none, { s with conflicts := s.conflicts + 1 }, ps)
      | some st' => go3 F st' (depth + 1) s budget useProbe ps
    match attempt first s ps with
    | (some x, s, ps) => (some x, s, ps)
    | (none, s, ps) => if s.gaveUp then (none, s, ps) else attempt (!first) s ps

/-- Everything a run produces, including the 0/1 assignment behind a "sat" answer. -/
structure Out3 where
  result : Result
  probe : ProbeStats
  model : Option (Array Bool)

/-- `useProbe = false` is the stage before probing; `true` adds the probing stage. -/
def solveFull (rows : List Triple) (budget : Nat) (useProbe : Bool) : Out3 := Id.run do
  let F := Hybrid.mkFormula rows
  let base : St := ⟨#[], #[], (List.replicate F.n none).toArray, (List.replicate F.rows.size false).toArray⟩
  let used := (rows.flatMap fun r => [r.1.1, r.2.1.1, r.2.2.1]).eraseDups.length
  let (res, w) := propagate3 F ⟨base, #[], #[]⟩ (F.rows.map Hybrid.rowParity) (F.rows.map row3Of)
  match res with
  | none => return ⟨⟨"unsat", { work := w }, 0, true⟩, {}, none⟩
  | some st =>
    let free := used - min used st.base.eqs.size
    let mut isPiv : Array Bool := (List.replicate F.n false).toArray
    for p in st.base.pivots do
      isPiv := isPiv.set! p true
    let freeVars := (List.range F.n).filter (fun v => !isPiv[v]! && F.occ[v]!.size > 0)
    match freeVars.find? (fun j => Hybrid.modelOk F (Hybrid.pointAt F st.base (fun v => v == j))) with
    | some j => return ⟨⟨"sat", { work := w }, free, true⟩, {}, some (Hybrid.pointAt F st.base (fun v => v == j))⟩
    | none =>
      let (x, s, ps) := go3 F st 0 { work := w } budget useProbe {}
      match x with
      | some sol => return ⟨⟨"sat", s, free, Hybrid.modelOk F sol⟩, ps, some sol⟩
      | none => return ⟨⟨if s.gaveUp then "gave-up" else "unsat", s, free, true⟩, ps, none⟩

def solveP (rows : List Triple) (budget : Nat) (useProbe : Bool) : Result × ProbeStats :=
  let o := solveFull rows budget useProbe
  (o.result, o.probe)

def solve (rows : List Triple) (budget : Nat) : Result := (solveP rows budget false).1

end Mod3
