import PCCert
import PCCertCost

/-!
# How big a certificate the closed loop writes

`PCCert.certify` is a `partial` loop, so Lean can't say anything about its output. This
file writes the same loop as total functions (structural recursion only), so it can, and
proves:

* `certifyT_size`: the certificate has size at most (|E| + n·C)·(C + 2), where |E| is the
  number of edges, n the number of vertices and C the number of columns (the monomials of
  degree 1 to d). For a fixed degree d, C grows like n^d, so this is polynomial in n.
* `answerT_sound`: its "no coloring" answer goes through the proven checker, so it is
  sound for every graph.
* `answerT_checkWork`: checking that certificate costs at most
  ((|E| + n·C)·(C + 2) + 1)·(4·C + 6) units (with `PCCertCost.checkWork_le`).

It is the same closure, in the same order, as `PCCert.certify`: edge equations first, then
each line whose leading column has degree below d is multiplied by y_0, …, y_(n−1), in the
order those lines became pivots; each new line is reduced by the pivots, leading column
first, as one `comb` step. Each loop has a budget fixed in advance:

* reducing one line takes at most C steps: each step cancels the current leading column
  and leaves only lower ones;
* at most C lines are ever multiplied: a line is queued only when it fills an empty slot
  of `pivotOf`, which has one slot per column.

The budgets are what the loop needs anyway, so they cut nothing off. The run checks this
on the named and hard graphs, where it writes exactly the certificates `certify` writes.
-/

namespace PCCertSize

open PCCert
open PCCertCost (csize stepSize checkWork checkWork_le)

/-- The loop's state. `pivotOf[k]`: the line whose leading column is k, if there is one. -/
structure St where
  lines : Array Line
  steps : Array Step
  pivotOf : Array (Option Nat)
  queue : Array Nat
  found : Bool

/-- The terms (c, j) that reduce `cur` by the pivots, leading column first, in at most
`fuel` steps. -/
def reduce (lines : Array Line) (pivotOf : Array (Option Nat)) : Nat → Line → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, terms => terms
  | fuel + 1, cur, terms =>
    if cur.p ||| cur.q = 0 then terms else
    match pivotOf[Nat.log2 (cur.p ||| cur.q)]? with
    | some (some j) =>
      let lead := Nat.log2 (cur.p ||| cur.q)
      let P := (lines[j]?).getD default
      let cl := Cert.coef3 cur.p cur.q lead % 3
      let cp := Cert.coef3 P.p P.q lead % 3
      let c := (3 - (cl * cp) % 3) % 3
      let f := addF (cur.p, cur.q) (scaleF c (P.p, P.q))
      reduce lines pivotOf fuel ⟨f.1, f.2, (cur.r + c * P.r) % 3⟩ (terms ++ [(c, j)])
    | _ => terms

/-- The new line at index i, reduced: one `comb` step when there is anything to reduce.
Returns the lines, the steps and the index of the final line. -/
def withComb (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (lines : Array Line) (steps : Array Step) (i : Nat) (terms : List (Nat × Nat)) :
    Array Line × Array Step × Nat :=
  if terms.isEmpty then (lines, steps, i) else
    match stepLine G cols idx lines (Step.comb i terms) with
    | none => (lines, steps, i)
    | some M => (lines.push M, steps.push (Step.comb i terms), lines.size)

/-- Record the final line `fin`: the contradiction 0 = r ≠ 0, or a new pivot (queued when its
leading column has degree below d). -/
def settle (degOf : Array Nat) (d : Nat) (st : St) (lines : Array Line) (steps : Array Step) (fin : Nat) : St :=
  let M := (lines[fin]?).getD default
  if M.p ||| M.q = 0 then
    { st with lines := lines, steps := steps, found := M.r % 3 != 0 }
  else
    match st.pivotOf[Nat.log2 (M.p ||| M.q)]? with
    | some none =>
      let lead := Nat.log2 (M.p ||| M.q)
      { st with lines := lines, steps := steps,
                pivotOf := st.pivotOf.set! lead (some fin),
                queue := if (degOf[lead]?).getD d < d then st.queue.push fin else st.queue }
    | _ => { st with lines := lines, steps := steps }

/-- Add one step (an edge equation or a product), then reduce and record its line. -/
def insertStep (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) (st : St) (s : Step) : St :=
  if st.found then st else
  match stepLine G cols idx st.lines s with
  | none => st
  | some L =>
    let lines1 := st.lines.push L
    let steps1 := st.steps.push s
    let terms := reduce lines1 st.pivotOf cols.size L []
    let r := withComb G cols idx lines1 steps1 (lines1.size - 1) terms
    settle degOf d st r.1 r.2.1 r.2.2

def edgesPhase (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) : List Nat → St → St
  | [], st => st
  | e :: rest, st => edgesPhase G cols idx degOf d rest (insertStep G cols idx degOf d st (Step.edge e))

def mulsPhase (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) (i : Nat) : List Nat → St → St
  | [], st => st
  | v :: rest, st => mulsPhase G cols idx degOf d i rest (insertStep G cols idx degOf d st (Step.mul v i))

/-- Multiply the queued lines, in order, by y_0, …, y_(n−1); at most `fuel` of them. -/
def queuePhase (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) (n : Nat) : Nat → Nat → St → St
  | 0, _, st => st
  | fuel + 1, qi, st =>
    match st.queue[qi]? with
    | some i => queuePhase G cols idx degOf d n fuel (qi + 1) (mulsPhase G cols idx degOf d i (List.range n) st)
    | none => st

/-- The closed loop at degree d, as total functions, writing its certificate. -/
def certifyT (G : Integrator.Graph) (d : Nat) : Option (List Step) :=
  let cols := columns G.n d
  let idx := indexOf cols
  let degOf := cols.map Integrator.monoDeg
  let st0 : St := ⟨#[], #[], Array.replicate cols.size none, #[], false⟩
  let st1 := edgesPhase G cols idx degOf d (List.range G.edges.size) st0
  let st2 := queuePhase G cols idx degOf d G.n cols.size 0 st1
  if st2.found then some st2.steps.toList else none

/-! ## The size of the certificate -/

theorem csize_append (l : List Step) (s : Step) : csize (l ++ [s]) = csize l + stepSize s := by
  induction l with
  | nil => simp [csize]
  | cons a rest ih => simp only [List.cons_append, csize, ih]; omega

theorem reduce_length (lines : Array Line) (pivotOf : Array (Option Nat)) :
    ∀ (fuel : Nat) (cur : Line) (terms : List (Nat × Nat)),
      (reduce lines pivotOf fuel cur terms).length ≤ terms.length + fuel := by
  intro fuel
  induction fuel with
  | zero => intro cur terms; simp [reduce]
  | succ k ih =>
    intro cur terms
    simp only [reduce]
    split
    · omega
    · split
      · refine Nat.le_trans (ih _ _) ?_
        simp only [List.length_append, List.length_singleton]
        omega
      · omega

theorem withComb_size (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (lines : Array Line) (steps : Array Step) (i : Nat) (terms : List (Nat × Nat)) :
    csize (withComb G cols idx lines steps i terms).2.1.toList ≤ csize steps.toList + 1 + terms.length := by
  unfold withComb
  split
  · simp only []
    omega
  · split
    · simp only []
      omega
    · simp only [Array.toList_push, csize_append, stepSize]
      omega

theorem settle_steps (degOf : Array Nat) (d : Nat) (st : St) (lines : Array Line) (steps : Array Step) (fin : Nat) :
    (settle degOf d st lines steps fin).steps = steps := by
  unfold settle
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- One step adds at most C + 2 to the certificate: the step itself, and one `comb` step with
at most C terms. -/
theorem insertStep_size (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) (st : St) (s : Step) (hs : stepSize s = 1) :
    csize (insertStep G cols idx degOf d st s).steps.toList ≤ csize st.steps.toList + (cols.size + 2) := by
  unfold insertStep
  split
  · omega
  · split
    · omega
    · rename_i L _
      dsimp only
      rw [settle_steps]
      have hw := withComb_size G cols idx (st.lines.push L) (st.steps.push s) ((st.lines.push L).size - 1)
        (reduce (st.lines.push L) st.pivotOf cols.size L [])
      have hr := reduce_length (st.lines.push L) st.pivotOf cols.size L []
      simp only [List.length_nil, Nat.zero_add] at hr
      simp only [Array.toList_push, csize_append, hs] at hw
      omega

theorem edgesPhase_size (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) :
    ∀ (es : List Nat) (st : St),
      csize (edgesPhase G cols idx degOf d es st).steps.toList ≤ csize st.steps.toList + es.length * (cols.size + 2) := by
  intro es
  induction es with
  | nil => intro st; simp [edgesPhase]
  | cons e rest ih =>
    intro st
    simp only [edgesPhase, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := ih (insertStep G cols idx degOf d st (Step.edge e))
    have h2 := insertStep_size G cols idx degOf d st (Step.edge e) rfl
    omega

theorem mulsPhase_size (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) (i : Nat) :
    ∀ (vs : List Nat) (st : St),
      csize (mulsPhase G cols idx degOf d i vs st).steps.toList ≤ csize st.steps.toList + vs.length * (cols.size + 2) := by
  intro vs
  induction vs with
  | nil => intro st; simp [mulsPhase]
  | cons v rest ih =>
    intro st
    simp only [mulsPhase, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := ih (insertStep G cols idx degOf d st (Step.mul v i))
    have h2 := insertStep_size G cols idx degOf d st (Step.mul v i) rfl
    omega

theorem queuePhase_size (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat)
    (degOf : Array Nat) (d : Nat) (n : Nat) :
    ∀ (fuel qi : Nat) (st : St),
      csize (queuePhase G cols idx degOf d n fuel qi st).steps.toList
        ≤ csize st.steps.toList + fuel * (n * (cols.size + 2)) := by
  intro fuel
  induction fuel with
  | zero => intro qi st; simp [queuePhase]
  | succ k ih =>
    intro qi st
    simp only [queuePhase]
    split
    · rename_i i _
      have h1 := ih (qi + 1) (mulsPhase G cols idx degOf d i (List.range n) st)
      have h2 := mulsPhase_size G cols idx degOf d i (List.range n) st
      simp only [List.length_range] at h2
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **How big a certificate the closed loop writes**: at most (|E| + n·C)·(C + 2), for every
graph, with |E| edges, n vertices and C columns. -/
theorem certifyT_size (G : Integrator.Graph) (d : Nat) (cert : List Step) (h : certifyT G d = some cert) :
    csize cert ≤ (G.edges.size + G.n * (columns G.n d).size) * ((columns G.n d).size + 2) := by
  unfold certifyT at h
  simp only at h
  split at h
  · cases h
    generalize hC : (columns G.n d).size = C
    have h1 := edgesPhase_size G (columns G.n d) (indexOf (columns G.n d)) ((columns G.n d).map Integrator.monoDeg) d
      (List.range G.edges.size) ⟨#[], #[], Array.replicate (columns G.n d).size none, #[], false⟩
    have h2 := queuePhase_size G (columns G.n d) (indexOf (columns G.n d)) ((columns G.n d).map Integrator.monoDeg) d
      G.n (columns G.n d).size 0
      (edgesPhase G (columns G.n d) (indexOf (columns G.n d)) ((columns G.n d).map Integrator.monoDeg) d
        (List.range G.edges.size) ⟨#[], #[], Array.replicate (columns G.n d).size none, #[], false⟩)
    simp only [List.length_range, hC] at h1 h2
    simp only [csize, Nat.zero_add] at h1
    rw [Nat.add_mul]
    have e : C * (G.n * (C + 2)) = G.n * C * (C + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm C G.n]
    omega
  · cases h

/-! ## Soundness and the checking cost -/

/-- "No coloring", only when the certificate passes the proven checker. -/
def answerT (G : Integrator.Graph) (d : Nat) : Bool :=
  match certifyT G d with
  | some cert => check G d cert
  | none => false

/-- The total loop's "no coloring" is sound, for every graph. -/
theorem answerT_sound (G : Integrator.Graph) (d : Nat) (h : answerT G d = true) : ¬ Colorable G := by
  unfold answerT at h
  split at h
  · exact check_sound G d _ h
  · cases h

/-- Checking the certificate the loop writes costs at most
((|E| + n·C)·(C + 2) + 1)·(4·C + 6) units, for every graph. -/
theorem answerT_checkWork (G : Integrator.Graph) (d : Nat) (cert : List Step) (h : certifyT G d = some cert) :
    checkWork G d cert ≤
      ((G.edges.size + G.n * (columns G.n d).size) * ((columns G.n d).size + 2) + 1) *
        (4 * (columns G.n d).size + 6) := by
  have h1 := checkWork_le G d cert
  have h2 := certifyT_size G d cert h
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega))

end PCCertSize
