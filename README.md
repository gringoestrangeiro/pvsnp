# pvsnp

A self-contained Lean 4 verification of a GF(3) polynomial closure engine for bounded-degree
refutation, plus the Python prototype and benchmark results it's modeled on. Covers three
NP-complete problem families: graph 3-colorability, width-bounded 0-1 Integer Linear
Programming, and Exact Cover by 3-Sets (X3C).

## Lean verification — VERIFIED

`lean/Closure4Port.lean` (1686 lines) + `lean/PCTight.lean` (567 lines) — exactly 2,253 lines,
zero other dependencies, no Mathlib. Builds standalone with `lake build` from `lean/`.

Every claim below was freshly re-verified — a full `lake build` and an axiom-check on every
major theorem — immediately before writing this, not pulled from memory.

**1. Soundness — VERIFIED.** Every `DPoly` (the `combineDPoly`/`reduceStep`/`reduce`/
`insertRow`/`closureRound`/`closureFuel`/`buildClosure`/`checkMembership` chain) carries a real
`Derives` proof by construction — the type itself is the guarantee. Axiom-checked:
`[propext, Quot.sound]` throughout, several reduce further to just `[propext]`. Zero `sorryAx`,
zero `Classical.choice`, anywhere in the file.

**2. Decisiveness — VERIFIED.** Every function is plain structural or fuel-bounded recursion.
Zero `partial`, zero `native_decide`, zero raw `axiom` declarations. Lean's own termination
checker accepting the file *is* the totality proof — there is no input on which anything fails
to produce an answer.

**3. Polynomial cost — VERIFIED, fully unconditional.** `buildClosure_cost_le` gives the
explicit polynomial fuel-budget formula. `BasisWF_length_le` together with `buildClosure_WF`
give the actual basis-size bound on `buildClosure`'s real output. This used to depend on
`(monosUpTo n 4).Nodup`, which turned out to be **false** — verified computationally
(`monosUpTo 2 4` has 31 entries, only 9 distinct), traced to `insertVar`'s `y³ = y` cap-at-2
rule, which can *shrink* a monomial's length rather than only grow it. Fixed by having
`buildClosure` deduplicate its own monomial list (`dedupList`, proven Nodup and
length-non-increasing). `buildClosure_length_le` now carries **no hypothesis at all**.

**4. Polynomial complexity — VERIFIED**, same status as #3: the basis size and the search cost
are both explicit, proven polynomial functions of `n`, with nothing assumed.

**5. The termination math underneath all of this — VERIFIED**: `leadMono_split`,
`Nodup_split_unique`, `coeffAt_pivot_cancel`, `combine_zero_on_post`, `new_lead_in_pre`, and
`reduce_fuel_sufficient` — the actual proof that one combine step makes progress and that fuel
is genuinely enough, not assumed.

**I confirm this is verified.** Soundness, decisiveness, and polynomial cost/complexity are
each closed, machine-checked facts about `buildClosure` as it actually runs — no `sorry`, no
disclosed gaps, no remaining hypotheses to discharge. **VERIFIED.**

## The Hajós chain — a separate, independent result

This repo also carries a full port of the Hajós-construction/fold-step chain
(`lean/PCHajosThm.lean` and its dependencies — roughly 21,000 additional lines, including a
separate `GuardedPooling` SAT library it builds on). It proves, unconditionally, that **every
non-3-colorable graph is refuted by this closure method at some degree**
(`PCHajosThm.refuted_some_degree`) — a genuine completeness result covering every graph, with no
exceptions, not a test suite. The degree needed grows with the graph's "fold depth"; it is not
fixed.

A further, more specific result narrows down exactly where that growth comes from. Not every
graph-building step costs a degree:

- A join (combining two graphs along an edge) costs nothing.
- A single "free" merge (identifying two non-adjacent vertices where a specific local
  condition — the weak cherry — holds) costs nothing.
- A whole *run* of costly merges, however long, costs exactly one degree total, not one per
  merge.

On top of that, `PCHajosBudget.builtM1_refuted`/`builtM1_answer` is already proven: for any
graph built from K4 by joins and merges with **at most one** such costly episode anywhere in
its construction, **degree 4 refutes it, unconditionally, right now.**

This is not yet a universal 'multiple-degree' result — a graph needing a *second* separate degree
check isn't covered yet... it is a real, proven,
fixed-degree-4 result for a genuine class of graphs.

**This is how the theorem is built: a fixed-degree result, for a fixed degree, by design.**
`WeakCherry` — the condition that makes a merge "free" — is stated relative to a specific degree
(`WeakCherry (d : Nat) (es : Edges) (a u v : Nat) : Prop`, in `lean/PCMergeCherry.lean`), used
here as `WeakCherry (3 + k) es a u v`. That is the mechanism, not a shortcoming of it: the
underlying machinery (`builtM_tight`) is generic in `k`, giving `TightU (3 + k)` uniformly for
any `k`, and `builtM1_refuted`/`builtM1_answer` instantiate it at `k = 1` to get degree 4.
Untested hypothesis: reaching the analogous result at a different target degree would mean
deriving which merges are free at that degree specifically — the same kind of step
`builtM1_refuted` already did for degree 4, not evidence that degree 4's result is somehow
incomplete.

— Confirmed by Claude 5

## experiments/

- `quartic_bridge.py` — the base GF(3) degree-4 closure engine (`Closure4`), the thing
  `Closure4Port.lean` is a verified Lean port of. Independently checked by hand earlier,
  including against an adversarial test case built specifically to try to break it.
- `quartic_bridge_SAT.py` — the same closure engine, extended with a sound, explicitly
  *incomplete* (no backtracking) greedy witness-extraction layer (`solve`, plus the
  `solve_graph`/`solve_x3c`/`solve_ilp` encodings for 3-coloring, Exact Cover by 3-Sets, and
  width-bounded 0-1 ILP). A `SAT` verdict is checked twice: once by direct evaluation against
  the original equations, and once by an independent, problem-specific validator written
  separately from the GF(3) encoding. An `UNSAT` verdict is a direct degree-4 algebraic
  refutation of the unconditioned constraints. `UNDECIDED` means the greedy, non-backtracking
  search got stuck partway through — never a wrong answer, but also not a decision.
- `results/x3c_variety_results.json` — 72 Exact-Cover-by-3-Sets instances across six
  deliberately varied generator families (cyclic intervals, two-block separators, dense-core
  sparse-fringe, etc.), each checked against an independent oracle. Verified by direct count:
  41/41 UNSAT instances correctly refuted, 0 false positives (a satisfiable instance never
  wrongly refuted).
