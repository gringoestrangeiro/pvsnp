import Mod3

/-!
# Integrator: "no coloring" as a sum (experiment)

The number of 3-colorings of a graph, written two exact ways.

**Vertex side (the cosine sum).** Give vertex v an angle θ_v = 120° × (its color). For an
edge, (2 − 2 cos(θ_u − θ_v)) / 3 is 1 when the colors differ and 0 when they match. The
product over the edges is 1 for a coloring and 0 otherwise, so its sum over all 3^n
assignments is the number of colorings N.

In mod-3 terms: a nonzero number mod 3 squares to 1, and (a − b)² ≡ a² + ab + b², so the
edge factor is "a² + ab + b² ≡ 1 (mod 3)" (`edgeOk_iff`).

**Edge side (averaging over the cube roots of unity).** Averaging over the roots of unity
expands the same product into a sum over flows: labels 0, 1, 2 on the edges, with what
flows out of each vertex equal to what flows in (mod 3). Each edge at 0 contributes 2 and
each edge not at 0 contributes −1, which gives

    3^m · N = 3^n · (−1)^m · Σ over flows of (−2)^(number of edges at 0).

On this side the terms have signs: "no coloring" means they cancel exactly. The flows are
the solutions of one mod-3 equation per vertex, which this file eliminates with the mod-3
echelon form of `Mod3.lean` (`flowSpace`).

Both sides have exponentially many terms (3^n assignments, 3^(m − rank) flows); this file
computes them exactly to define and check "no coloring", not to decide it fast.
-/

open GuardedPooling

namespace Integrator

/-- A graph on vertices 0 … n − 1; edge (u, v) is oriented from u to v. -/
structure Graph where
  n : Nat
  edges : Array (Nat × Nat)

/-- The edge factor in the algebra's own terms. -/
def edgeOk (a b : Nat) : Bool := (a * a + a * b + b * b) % 3 == 1

theorem edgeOk_iff : ∀ a b : Fin 3, edgeOk a.val b.val = true ↔ a ≠ b := by decide

/-- 2·cos(θ_a − θ_b) for angles 120° × color: 2 when the colors match, −1 otherwise. -/
def twoCos (a b : Nat) : Int := if a % 3 == b % 3 then 2 else -1

/-- Three times the cosine edge factor (2 − 2 cos(θ_a − θ_b)) / 3. -/
def factor3 (a b : Nat) : Int := 2 - twoCos a b

theorem factor3_eq : ∀ a b : Fin 3, factor3 a.val b.val = if edgeOk a.val b.val then 3 else 0 := by decide

/-- Neighbors with a smaller index, for each vertex. -/
def earlierNeighbors (G : Graph) : Array (Array Nat) := Id.run do
  let mut adj : Array (Array Nat) := (List.replicate G.n #[]).toArray
  for e in G.edges do
    let (u, v) := (min e.1 e.2, max e.1 e.2)
    adj := adj.modify v (·.push u)
  return adj

/-- The vertex-side sum, taken vertex by vertex: a color whose edge factor to an earlier
neighbor is 0 makes every assignment below it contribute 0, so it is skipped. -/
partial def countFrom (G : Graph) (adj : Array (Array Nat)) (col : Array Nat) (v : Nat) : Nat :=
  if v ≥ G.n then 1
  else (List.range 3).foldl (fun acc c =>
    if adj[v]!.all (fun u => edgeOk c col[u]!) then acc + countFrom G adj (col.set! v c) (v + 1) else acc) 0

/-- N: the number of 3-colorings. -/
def vertexCount (G : Graph) : Nat :=
  countFrom G (earlierNeighbors G) (List.replicate G.n 0).toArray 0

/-- One mod-3 equation per vertex over the edges: out-edges with coefficient 1, in-edges
with coefficient 2 (= −1), right side 0. Their solutions are the flows. -/
def conservationRows (G : Graph) : Array Mod3.Row3 := Id.run do
  let mut rows : Array Mod3.Row3 := #[]
  for v in [0:G.n] do
    let mut p := 0
    let mut q := 0
    for i in [0:G.edges.size] do
      let e := G.edges[i]!
      if e.1 == v then p := p ||| (1 <<< i)
      if e.2 == v then q := q ||| (1 <<< i)
    rows := rows.push ⟨p, q, 0⟩
  return rows

/-- The flow equations in mod-3 echelon form (each pivot only in its own row). -/
def flowSpace (G : Graph) : Mod3.St3 := Id.run do
  let mut st : Mod3.St3 := ⟨⟨#[], #[], #[], #[]⟩, #[], #[]⟩
  for r in conservationRows G do
    match (Mod3.addEq3 st r).1 with
    | some (st', _) => st := st'
    | none => pure ()  -- not reachable: every right side is 0
  return st

/-- Edges that are not pivots: their labels can be chosen freely. -/
def freeEdges (G : Graph) (st : Mod3.St3) : Array Nat :=
  ((List.range G.edges.size).filter (fun i => !st.piv.contains i)).toArray

/-- How many flows have exactly z edges at 0, for z = 0 … m. Walks all 3^(free edges) flows. -/
def flowHistogram (G : Graph) : Array Nat := Id.run do
  let st := flowSpace G
  let m := G.edges.size
  let free := freeEdges G st
  let mut hist : Array Nat := (List.replicate (m + 1) 0).toArray
  for a in [0:3 ^ free.size] do
    let mut x : Array Nat := (List.replicate m 0).toArray
    let mut t := a
    for j in free do
      x := x.set! j (t % 3)
      t := t / 3
    for i in [0:st.rows.size] do
      let row := st.rows[i]!
      let mut s := 0
      for j in free do
        s := s + Mod3.coef row j * x[j]!
      x := x.set! st.piv[i]! ((3 - s % 3) % 3)
    let z := (x.filter (· == 0)).size
    hist := hist.modify z (· + 1)
  return hist

/-- Σ over flows of (−2)^(edges at 0). -/
def flowSum (hist : Array Nat) : Int := Id.run do
  let mut s : Int := 0
  for z in [0:hist.size] do
    s := s + (hist[z]! : Int) * (-2 : Int) ^ z
  return s

/-- 3^m · N = 3^n · (−1)^m · Σ over flows of (−2)^(edges at 0). -/
def identityHolds (G : Graph) (N : Nat) (hist : Array Nat) : Bool :=
  (3 : Int) ^ G.edges.size * N == (3 : Int) ^ G.n * (-1 : Int) ^ G.edges.size * flowSum hist

/-- A graph from an edge list, its vertices renumbered 0, 1, … in increasing order (vertices
with no edge are left out, as in the coloring rows). -/
def ofEdges (es : List (Nat × Nat)) : Graph := Id.run do
  let vs := ((es.flatMap fun e => [e.1, e.2]).eraseDups.toArray.qsort (· < ·))
  let idx := fun (v : Nat) => (vs.findIdx? (· == v)).getD 0
  return ⟨vs.size, (es.map fun e => (idx e.1, idx e.2)).toArray⟩

/-! ## Contraction of the flow sum

Write Z = Σ over flows of Π over edges of w_e(k_e), so N = 3^(n − m) · Z, starting from
w(0) = 2, w(1) = w(2) = −1. Weights stay symmetric (w(1) = w(2)), so edge directions never
matter. Each step below eliminates part of the mod-3 system exactly, the way the contraction
eliminates a variable with a linear equation, and keeps Z exact:

* a loop: its flow is free, so Z picks up w(0) + 2 w(1);
* a vertex with one edge: that edge's flow is 0, so Z picks up w(0);
* a vertex with two edges (to a and b): both carry the same flow, so they become one edge
  a–b with weight w1(x) · w2(x);
* two parallel edges: only the sum of their flows is seen outside, so they become one edge
  whose weight is the convolution (mod 3) of the two.

What is left when no step applies is the core: no loops, no parallel edges, every vertex
on 3 or more edges. If the core is empty, Z (and so N) is computed in polynomial time and
the steps are the certificate. -/

/-- An edge with its weight: w(0), and w(1) = w(2). -/
structure WEdge where
  a : Nat
  b : Nat
  w0 : Int
  w1 : Int
deriving Inhabited

/-- Series merge: both edges carry the same flow. -/
def series (e f : WEdge) (a b : Nat) : WEdge := ⟨a, b, e.w0 * f.w0, e.w1 * f.w1⟩

/-- Parallel merge: the convolution mod 3 (0 = 0+0 = 1+2 = 2+1; 1 = 0+1 = 1+0 = 2+2). -/
def parallel (e f : WEdge) : WEdge :=
  ⟨e.a, e.b, e.w0 * f.w0 + 2 * e.w1 * f.w1, e.w0 * f.w1 + e.w1 * f.w0 + e.w1 * f.w1⟩

structure Reduced where
  factor : Int
  edges : Array WEdge
  steps : Nat
deriving Inhabited

/-- One elimination step, if any applies. -/
def reduceStep (n : Nat) (es : Array WEdge) : Option (Int × Array WEdge) := Id.run do
  -- a loop
  for i in [0:es.size] do
    let e := es[i]!
    if e.a == e.b then return some (e.w0 + 2 * e.w1, es.eraseIdx! i)
  -- parallel edges
  let mut seen : Std.HashMap (Nat × Nat) Nat := {}
  for i in [0:es.size] do
    let e := es[i]!
    let key := (min e.a e.b, max e.a e.b)
    match seen.get? key with
    | some j =>
      let merged := parallel es[j]! e
      return some (1, (es.set! j merged).eraseIdx! i)
    | none => seen := seen.insert key i
  -- a vertex on one or two edges
  let mut deg : Array Nat := (List.replicate n 0).toArray
  for e in es do
    deg := (deg.modify e.a (· + 1)).modify e.b (· + 1)
  for v in [0:n] do
    if deg[v]! == 1 || deg[v]! == 2 then
      let inc := ((List.range es.size).filter (fun i => es[i]!.a == v || es[i]!.b == v)).toArray
      if inc.size == 1 then
        return some (es[inc[0]!]!.w0, es.eraseIdx! inc[0]!)
      if inc.size == 2 then
        let e := es[inc[0]!]!
        let f := es[inc[1]!]!
        let a := if e.a == v then e.b else e.a
        let b := if f.a == v then f.b else f.a
        -- remove the higher index first so the lower one stays valid
        let rest := (es.eraseIdx! inc[1]!).eraseIdx! inc[0]!
        return some (1, rest.push (series e f a b))
  return none

/-- Apply steps until none applies. -/
partial def reduceAll (n : Nat) (es : Array WEdge) (factor : Int) (steps : Nat) : Reduced :=
  match reduceStep n es with
  | none => ⟨factor, es, steps⟩
  | some (c, es') => reduceAll n es' (factor * c) (steps + 1)

def contract (G : Graph) : Reduced :=
  reduceAll G.n (G.edges.map fun e => (⟨e.1, e.2, 2, -1⟩ : WEdge)) 1 0

/-- The core as a plain graph on its own vertices (renumbered), with the weights kept aside. -/
def coreGraph (r : Reduced) : Graph × Array WEdge :=
  let G := ofEdges (r.edges.toList.map fun e => (e.a, e.b))
  (G, r.edges)

/-- Z of the core, by walking all its flows (exponential; for checking only). -/
def coreSum (r : Reduced) : Int := Id.run do
  if r.edges.isEmpty then return 1
  let (G, ws) := coreGraph r
  let st := flowSpace G
  let m := G.edges.size
  let free := freeEdges G st
  let mut total : Int := 0
  for a in [0:3 ^ free.size] do
    let mut x : Array Nat := (List.replicate m 0).toArray
    let mut t := a
    for j in free do
      x := x.set! j (t % 3)
      t := t / 3
    for i in [0:st.rows.size] do
      let row := st.rows[i]!
      let mut s := 0
      for j in free do
        s := s + Mod3.coef row j * x[j]!
      x := x.set! st.piv[i]! ((3 - s % 3) % 3)
    let mut p : Int := 1
    for i in [0:m] do
      p := p * (if x[i]! == 0 then ws[i]!.w0 else ws[i]!.w1)
    total := total + p
  return total

/-- 3^m · N = 3^n · factor · Z(core), with the original n and m. -/
def contractionHolds (G : Graph) (N : Nat) (r : Reduced) : Bool :=
  (3 : Int) ^ G.edges.size * N == (3 : Int) ^ G.n * r.factor * coreSum r

/-- Size of the core: vertices on at least one edge, edges, and flow dimension (edges minus rank). -/
def coreSize (r : Reduced) : Nat × Nat × Nat :=
  if r.edges.isEmpty then (0, 0, 0) else
  let (G, _) := coreGraph r
  let st := flowSpace G
  (G.n, G.edges.size, G.edges.size - st.piv.size)

/-- Width of the core under min-degree elimination: eliminating a vertex joins its neighbors.
Exact elimination of the sum along this order costs about 3^(width + 1) per vertex. -/
def eliminationWidth (G : Graph) : Nat := Id.run do
  let mut adj : Array (Array Nat) := (List.replicate G.n #[]).toArray
  for e in G.edges do
    if e.1 != e.2 then
      if !adj[e.1]!.contains e.2 then adj := adj.modify e.1 (·.push e.2)
      if !adj[e.2]!.contains e.1 then adj := adj.modify e.2 (·.push e.1)
  let mut alive : Array Bool := (List.replicate G.n true).toArray
  let mut width := 0
  for _ in [0:G.n] do
    let mut best := G.n
    let mut bestDeg := G.n + 1
    for v in [0:G.n] do
      if alive[v]! && adj[v]!.size < bestDeg then
        best := v
        bestDeg := adj[v]!.size
    if best == G.n then break
    width := max width bestDeg
    let nb := adj[best]!
    for u in nb do
      adj := adj.modify u (fun l => l.filter (· != best))
    for u in nb do
      for w in nb do
        if u != w && !adj[u]!.contains w then adj := adj.modify u (·.push w)
    alive := alive.set! best false
    adj := adj.set! best #[]
  return width

/-! ## Mod-3 linearization of the edge equations

On each edge, y_u² + y_u·y_v + y_v² = 1 (mod 3), with one mod-3 unknown y per vertex; a
graph has no coloring exactly when these equations have no common solution. At degree d,
every edge equation is multiplied by every product of at most d − 2 unknowns, every product
of unknowns (y³ = y in mod 3, so exponents stay 1 or 2) becomes an unknown of its own, and
the mod-3 elimination of `Mod3.lean` runs on the result. Deriving 0 = 1 proves "no
coloring" (a mod-3 Nullstellensatz certificate of degree d); a coloring always gives a
solution, so a colorable graph is never refuted.

Removing a vertex with at most 2 neighbors never changes whether a graph can be colored (it
can always be colored last), so the test runs on what is left: the 3-core. -/

/-- The 3-core: repeatedly drop vertices with at most 2 neighbors; renumbered. -/
def threeCore (G : Graph) : Graph := Id.run do
  let mut alive : Array Bool := (List.replicate G.n true).toArray
  let mut changed := true
  while changed do
    changed := false
    let mut deg : Array Nat := (List.replicate G.n 0).toArray
    for e in G.edges do
      if alive[e.1]! && alive[e.2]! then
        deg := (deg.modify e.1 (· + 1)).modify e.2 (· + 1)
    for v in [0:G.n] do
      if alive[v]! && deg[v]! ≤ 2 then
        alive := alive.set! v false
        changed := true
  let kept := G.edges.toList.filter (fun e => alive[e.1]! && alive[e.2]!)
  return ofEdges kept

/-- A product of unknowns: (vertex, exponent 1 or 2) pairs, sorted by vertex. -/
abbrev Mono := List (Nat × Nat)

def monoDeg (t : Mono) : Nat := t.foldl (fun s p => s + p.2) 0

/-- Product of two monomials, with y³ = y (so y·y² = y and y²·y² = y²). -/
def monoMul : Mono → Mono → Mono
  | [], t => t
  | s, [] => s
  | (v, a) :: s, (w, b) :: t =>
    if v < w then (v, a) :: monoMul s ((w, b) :: t)
    else if w < v then (w, b) :: monoMul ((v, a) :: s) t
    else (v, if a + b ≥ 3 then (a + b - 1) % 2 + 1 else a + b) :: monoMul s t

/-- All monomials of degree at most D in vertices 0 … k − 1. -/
def monosUpTo (k D : Nat) : Array Mono := Id.run do
  -- extend from the highest vertex used, so each monomial is built once
  let mut out : Array Mono := #[[]]
  let mut frontier : Array (Mono × Nat) := #[([], 0)]  -- (monomial, next vertex allowed)
  for _ in [0:D] do
    let mut next : Array (Mono × Nat) := #[]
    for (t, lo) in frontier do
      for v in [lo:k] do
        for e in [1, 2] do
          if monoDeg t + e ≤ D then
            let t' := t ++ [(v, e)]
            next := next.push (t', v + 1)
    out := out ++ next.map (·.1)
    frontier := next
  return out

/-- A polynomial: (coefficient mod 3, monomial) terms. -/
abbrev Poly := List (Nat × Mono)

/-- The linearized system at degree d for degree-2 base polynomials in k unknowns: every
base polynomial times every monomial of degree at most d − 2, each product of unknowns an
unknown of its own, then mod-3 elimination. `none` when it would exceed `maxRows`
equations; otherwise whether elimination derives 0 = 1, with the numbers of equations
and unknowns. -/
def nsSystem (k : Nat) (polys : Array Poly) (d maxRows : Nat) : Option (Bool × Nat × Nat) := Id.run do
  let mults := monosUpTo k (d - 2)
  if polys.size * mults.size > maxRows then return none
  let mut index : Std.HashMap Mono Nat := {}
  let mut st : Mod3.St3 := ⟨⟨#[], #[], #[], #[]⟩, #[], #[]⟩
  let mut rows := 0
  for poly in polys do
    for t in mults do
      -- the equation t · poly = 0, constant term moved to the right
      let mut coefs : Std.HashMap Mono Nat := {}
      for (c, m) in poly do
        let tm := monoMul t m
        coefs := coefs.insert tm ((coefs.getD tm 0 + c) % 3)
      let mut p := 0
      let mut q := 0
      let mut rhs := 0
      for (tm, c) in coefs.toList do
        if c != 0 then
          if tm.isEmpty then rhs := (3 - c) % 3
          else
            let i := (index.get? tm).getD index.size
            if i == index.size then index := index.insert tm i
            if c == 1 then p := p ||| (1 <<< i) else q := q ||| (1 <<< i)
      rows := rows + 1
      match (Mod3.addEq3 st ⟨p, q, rhs⟩).1 with
      | none => return some (true, rows, index.size)
      | some (st', _) => st := st'
  return some (false, rows, index.size)

/-- The edge equations y_u² + y_u y_v + y_v² − 1 = 0, in the unknowns y_0 … y_(n−1). -/
def edgePolys (G : Graph) : Array Poly :=
  G.edges.map fun e =>
    let (u, v) := (min e.1 e.2, max e.1 e.2)
    [(1, [(u, 2)]), (1, [(u, 1), (v, 1)]), (1, [(v, 2)]), (2, [])]

def nsRefutes (G : Graph) (d maxRows : Nat) : Option (Bool × Nat × Nat) :=
  nsSystem G.n (edgePolys G) d maxRows

/-- The rule fixed in advance: one new unknown per edge, z_e = y_u · y_v (unknown n + e),
counted as degree 1. For each edge, its definition z_e − y_u y_v = 0 and the edge
equation written with it, y_u² + z_e + y_v² − 1 = 0. z_e is a mod-3 value, so z³ = z
holds for it too. Defined unknowns never change whether the equations can be solved. -/
def extPolys (G : Graph) : Array Poly := Id.run do
  let mut out : Array Poly := #[]
  for i in [0:G.edges.size] do
    let e := G.edges[i]!
    let (u, v) := (min e.1 e.2, max e.1 e.2)
    let z := G.n + i
    out := out.push [(1, [(z, 1)]), (2, [(u, 1), (v, 1)])]
    out := out.push [(1, [(u, 2)]), (1, [(z, 1)]), (1, [(v, 2)]), (2, [])]
  return out

def nsRefutesExt (G : Graph) (d maxRows : Nat) : Option (Bool × Nat × Nat) :=
  nsSystem (G.n + G.edges.size) (extPolys G) d maxRows

/-! ## The closed loop at a fixed degree

The one-shot test multiplies only the original edge equations. The closed loop also
multiplies everything it derives: every derived equation of degree below d is multiplied
by every unknown and fed back, until nothing new appears. Nothing above degree d is ever
kept, so the cost stays polynomial for a fixed d. Deriving 0 = 1 proves "no coloring".

Unknowns are numbered by degree, and the elimination always takes a row's highest unknown
as its pivot, so a row's pivot is its highest-degree term. The rows whose pivot has degree
below d are then exactly a basis of the derived equations of degree below d: those are the
ones the loop multiplies. A row only ever changes by adding later rows of lower pivot, so
multiplying each such row once, as it was when it entered, covers them all. -/

/-- The terms of a row as (coefficient, column) pairs. -/
def rowTerms (r : Mod3.Row3) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut s := r.p ||| r.n
  while s != 0 do
    let i := Nat.log2 s
    out := out.push ((if r.p.testBit i then 1 else 2), i)
    s := s ^^^ (1 <<< i)
  return out

/-- The same insertion as `Mod3.addEq3` (reduce by the pivots, normalize, eliminate the new
pivot from every row), on the row and pivot arrays passed separately, so that a caller
that hands them over can have them updated in place rather than copied. `none`: 0 = 1. -/
def addRow (rows : Array Mod3.Row3) (piv : Array Nat) (e0 : Mod3.Row3) :
    Option (Array Mod3.Row3 × Array Nat) := Id.run do
  let mut e := e0
  for i in [0:rows.size] do
    let c := Mod3.coef e piv[i]!
    if c != 0 then
      e := if c == 1 then Mod3.add3 e (Mod3.neg3 rows[i]!) else Mod3.add3 e rows[i]!
  if Mod3.supp e == 0 then
    return if e.r != 0 then none else some (rows, piv)
  let q := Nat.log2 (Mod3.supp e)
  if Mod3.coef e q == 2 then e := Mod3.neg3 e
  let mut out := rows
  for i in [0:out.size] do
    let c := Mod3.coef out[i]! q
    if c != 0 then
      out := out.set! i (if c == 1 then Mod3.add3 out[i]! (Mod3.neg3 e) else Mod3.add3 out[i]! e)
  return some (out.push e, piv.push q)

/-- The closed loop with `addRow`, the arrays handed over at each step (no reference to
the old state is kept across an insertion). Same equations in the same order as
`pcRefutes`, so the same answer. -/
def pcRefutesLean (G : Graph) (d maxCols : Nat) : Option (Bool × Nat × Nat × Nat) := Id.run do
  let monos := ((monosUpTo G.n d).filter (!·.isEmpty)).qsort (fun a b => monoDeg a < monoDeg b)
  if monos.size > maxCols then return none
  let mut index : Std.HashMap Mono Nat := {}
  for i in [0:monos.size] do
    index := index.insert monos[i]! i
  let degOf := monos.map monoDeg
  let mut rows : Array Mod3.Row3 := #[]
  let mut piv : Array Nat := #[]
  let mut queue : Array Mod3.Row3 := #[]
  let mut fed := 0
  for poly in edgePolys G do
    let mut p := 0
    let mut q := 0
    let mut rhs := 0
    for (c, m) in poly do
      if m.isEmpty then rhs := (3 - c) % 3
      else
        let i := index.getD m 0
        if c == 1 then p := p ||| (1 <<< i) else q := q ||| (1 <<< i)
    let before := rows.size
    match addRow rows piv ⟨p, q, rhs⟩ with
    | none => return some (true, fed, before, monos.size)
    | some (rows', piv') =>
      if rows'.size > before && degOf[piv'.back!]! < d then queue := queue.push rows'.back!
      rows := rows'
      piv := piv'
  let mut qi := 0
  while qi < queue.size do
    let r := queue[qi]!
    qi := qi + 1
    let terms := rowTerms r
    for v in [0:G.n] do
      let mut coefs : Std.HashMap Nat Nat := {}
      for (c, i) in terms do
        let j := index.getD (monoMul [(v, 1)] monos[i]!) 0
        coefs := coefs.insert j ((coefs.getD j 0 + c) % 3)
      if r.r != 0 then
        let j := index.getD [(v, 1)] 0
        coefs := coefs.insert j ((coefs.getD j 0 + (3 - r.r)) % 3)
      let mut p := 0
      let mut q := 0
      for (j, c) in coefs.toList do
        if c == 1 then p := p ||| (1 <<< j)
        else if c == 2 then q := q ||| (1 <<< j)
      fed := fed + 1
      let before := rows.size
      match addRow rows piv ⟨p, q, 0⟩ with
      | none => return some (true, fed, before, monos.size)
      | some (rows', piv') =>
        if rows'.size > before && degOf[piv'.back!]! < d then queue := queue.push rows'.back!
        rows := rows'
        piv := piv'
  return some (false, fed, rows.size, monos.size)

/-- The closed loop at degree d on the edge equations. `none` if there are more than
`maxCols` unknowns; otherwise (refuted, products fed back, rank, unknowns). -/
def pcRefutes (G : Graph) (d maxCols : Nat) : Option (Bool × Nat × Nat × Nat) := Id.run do
  let monos := ((monosUpTo G.n d).filter (!·.isEmpty)).qsort (fun a b => monoDeg a < monoDeg b)
  if monos.size > maxCols then return none
  let mut index : Std.HashMap Mono Nat := {}
  for i in [0:monos.size] do
    index := index.insert monos[i]! i
  let degOf := monos.map monoDeg
  let mut st : Mod3.St3 := ⟨⟨#[], #[], #[], #[]⟩, #[], #[]⟩
  let mut queue : Array Mod3.Row3 := #[]
  let mut fed := 0
  -- the edge equations
  for poly in edgePolys G do
    let mut p := 0
    let mut q := 0
    let mut rhs := 0
    for (c, m) in poly do
      if m.isEmpty then rhs := (3 - c) % 3
      else
        let i := index.getD m 0
        if c == 1 then p := p ||| (1 <<< i) else q := q ||| (1 <<< i)
    match (Mod3.addEq3 st ⟨p, q, rhs⟩).1 with
    | none => return some (true, fed, st.rows.size, monos.size)
    | some (st', _) =>
      if st'.rows.size > st.rows.size && degOf[st'.piv.back!]! < d then queue := queue.push st'.rows.back!
      st := st'
  -- the loop: multiply each new equation of degree below d by every unknown, feed it back
  let mut qi := 0
  while qi < queue.size do
    let r := queue[qi]!
    qi := qi + 1
    let terms := rowTerms r
    for v in [0:G.n] do
      let mut coefs : Std.HashMap Nat Nat := {}
      for (c, i) in terms do
        let j := index.getD (monoMul [(v, 1)] monos[i]!) 0
        coefs := coefs.insert j ((coefs.getD j 0 + c) % 3)
      -- the right side r moves left as −r·y_v
      if r.r != 0 then
        let j := index.getD [(v, 1)] 0
        coefs := coefs.insert j ((coefs.getD j 0 + (3 - r.r)) % 3)
      let mut p := 0
      let mut q := 0
      for (j, c) in coefs.toList do
        if c == 1 then p := p ||| (1 <<< j)
        else if c == 2 then q := q ||| (1 <<< j)
      fed := fed + 1
      match (Mod3.addEq3 st ⟨p, q, 0⟩).1 with
      | none => return some (true, fed, st.rows.size, monos.size)
      | some (st', _) =>
        if st'.rows.size > st.rows.size && degOf[st'.piv.back!]! < d then queue := queue.push st'.rows.back!
        st := st'
  return some (false, fed, st.rows.size, monos.size)

/-- The Mycielski construction: copies of the vertices plus one apex. It keeps a graph
free of triangles and raises the number of colors needed by one (C5 gives the Grötzsch
graph). -/
def mycielski (n : Nat) (es : List (Nat × Nat)) : List (Nat × Nat) :=
  es ++ es.flatMap (fun e => [(e.1, n + e.2), (e.2, n + e.1)]) ++ (List.range n).map (fun i => (2 * n, n + i))

/-- Small graphs with no coloring where degree 4 alone may not be enough. -/
def hard : List (String × List (Nat × Nat)) :=
  let cyc := fun (k : Nat) => (List.range k).map fun i => (i, (i + 1) % k)
  [ ("Grotzsch (Mycielski of C5)", mycielski 5 (cyc 5)),
    ("Chvatal", [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7),
      (3, 9), (4, 5), (4, 8), (5, 10), (5, 11), (6, 10), (6, 11), (7, 8), (7, 11), (8, 10), (9, 10), (9, 11)]),
    ("Mycielski of C7", mycielski 7 (cyc 7)) ]

/-- The smallest degree from 2 to `dMax` that refutes, if any within the size limit;
also the largest degree that was tried. -/
def nsDegree (G : Graph) (dMax maxRows : Nat) : Option Nat × Nat := Id.run do
  let mut tried := 0
  for d in [2:dMax + 1] do
    match nsRefutes G d maxRows with
    | none => return (none, tried)
    | some (true, _, _) => return (some d, d)
    | some (false, _, _) => tried := d
  return (none, tried)

/-- Graphs with a known answer. -/
def named : List (String × Bool × List (Nat × Nat)) :=
  let cyc := fun (k off : Nat) => (List.range k).map fun i => (off + i, off + (i + 1) % k)
  let wheel := fun (k : Nat) => (List.range k).map (fun i => (0, 1 + i)) ++ cyc k 1
  [ ("edge", true, [(0, 1)]),
    ("triangle", true, cyc 3 0),
    ("C5", true, cyc 5 0),
    ("K4", false, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
    ("W4 (hub + 4-cycle)", true, wheel 4),
    ("W5 (hub + 5-cycle)", false, wheel 5),
    ("W7 (hub + 7-cycle)", false, wheel 7),
    ("K3,3", true, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]),
    ("Moser spindle", false, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]),
    ("Petersen", true, cyc 5 0 ++ (List.range 5).map (fun i => (i, 5 + i)) ++
        (List.range 5).map (fun i => (5 + i, 5 + (i + 2) % 5))),
    ("Grotzsch", false, cyc 5 0 ++ (List.range 5).flatMap (fun i => [(5 + i, (i + 4) % 5), (5 + i, (i + 1) % 5)]) ++
        (List.range 5).map (fun i => (10, 5 + i))) ]

end Integrator
