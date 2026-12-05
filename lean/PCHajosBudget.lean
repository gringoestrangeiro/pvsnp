import PCMergeCherry

/-!
# A run of merges costs one degree

* `rename_tight`: take a loop-free graph tight at degree d (d ≥ 2) and a renaming ρ that never
  sends both ends of an edge to the same vertex. Any run of merges is one such renaming
  (`mergesEdges_eq`). The renamed graph is tight at degree d + 1.
  - Remove a renamed edge f. Take the old derivation for one edge e behind f, and rename it.
  - Among the removed edges, it uses only copies of f.
  - One multiplication by f's difference drops them all (`PCMergeCherry.drop_edge`). That
    leaves (y − y')², and t³ = t brings it back to y − y'.
  So the cost is one degree for the whole run, not one per merge, whatever the shared
  neighbours look like.
* `merge_costs_one`: the one-merge case, through the cherries.
* `pair_of_tightU`: tight at d gives, for any two edges e and f, the product of their
  differences at d + 1 from the graph without both.
* `BuiltM k es`: graphs built from K4 by joins and renamings. k counts the costly renamings on
  any branch of the construction. `rename` (any run of merges at once) costs one degree.
  `mergeFree` costs nothing: it is a merge whose shared neighbours have the weak cherry at the
  current degree.
* `builtM_tight`: every such graph is tight at degree 3 + k.
* `builtM1_refuted`, `builtM1_answer`, `builtM1_not_colorable`: with at most one costly renaming
  on any branch, degree 4 refutes the graph, the program at degree 4 answers "no coloring", and
  the graph has no 3-coloring.
* `builtJ_merges4`: every run of merges of a graph built from K4 by joins is in that class.
* `k4_join_free_merge`: a merge of a join of two copies of K4 is free.

Not covered: a join along an edge of a renamed graph, followed by more merges. That is a second
costly renaming on one branch.
-/

namespace PCHajosBudget

open PCTight PCMerge PCJoin PCMergeCherry

/-- A graph tight at degree d (d ≥ 2) that has an edge is refuted at degree d. -/
theorem refuted_of_tightU {d : Nat} (hd : 2 ≤ d) {es : Edges} (t : TightU d es)
    {e : Nat × Nat} (he : e ∈ es) : Derives d (edgeEqs es) (.const 1) :=
  refute_of_edge e.1 e.2 hd (ax_edge hd he)
    ((t e he).mono (edgeEqs_sub fun _ hg => (mem_delU.1 hg).1))

/-! ## Renaming costs one degree -/

/-- **A renaming costs one degree.** If a loop-free graph is tight at degree d (d ≥ 2), and ρ
never sends both ends of an edge to the same vertex, then the renamed graph is tight at degree
d + 1. -/
theorem rename_tight {d : Nat} (hd : 2 ≤ d) {es : Edges} (ρ : Nat → Nat)
    (hρ : ∀ g ∈ es, ρ g.1 ≠ ρ g.2) (t : TightU d es) :
    TightU (d + 1) (es.map (emap ρ)) := by
  intro f' hf'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf'
  have π : Derives d (edgeEqs ((delU es e).map (emap ρ))) (Lin (ρ e.1) (ρ e.2)) := by
    rw [edgeEqs_map]
    exact (t e he).rename ρ
  have hX : ∀ g ∈ (delU es e).map (emap ρ),
      g ∈ delU (es.map (emap ρ)) (emap ρ e) ∨ Same g (ρ e.1, ρ e.2) := by
    intro g hg
    by_cases hs : Same g (ρ e.1, ρ e.2)
    · exact Or.inr hs
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact Or.inl (mem_delU.2 ⟨List.mem_map.2 ⟨g0, (mem_delU.1 hg0).1, rfl⟩, hs⟩)
  have hne : ∃ g, g ∈ delU (es.map (emap ρ)) (emap ρ e) := by
    refine Classical.byContradiction fun hnone => ?_
    refine not_only_edge (X := (delU es e).map (emap ρ)) (hρ e he) (hρ e he)
      (fun g hg => ?_) π
    rcases hX g hg with h | h
    · exact absurd ⟨g, h⟩ hnone
    · exact h
  exact lin_of_sq (ρ e.1) (ρ e.2) (by omega) (drop_edge hd hX hne π)

/-- **Every merge costs at most one degree** (the one-merge case, through the cherries). -/
theorem merge_costs_one {d : Nat} (hd : 2 ≤ d) {es : Edges} {u v : Nat} (huv : u ≠ v)
    (hloop : ∀ g ∈ es, g.1 ≠ g.2) (hnadj : ∀ g ∈ es, ¬ (g = (u, v) ∨ g = (v, u)))
    (t : TightU d es) : TightU (d + 1) (mergeEdges es u v) :=
  merge_tight (by omega) huv hloop hnadj (tightU_lift t (Nat.le_succ d))
    fun a _ _ ha hb => cherries_of_tightU hd hloop t a u v huv ha hb

/-! ## A run of merges is one renaming -/

/-- Apply a run of merges: for each pair p in turn, glue p.2 onto p.1. -/
def mergesEdges : Edges → List (Nat × Nat) → Edges
  | es, [] => es
  | es, p :: ps => mergesEdges (mergeEdges es p.1 p.2) ps

/-- The run's renaming. -/
def glAll : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | p :: ps, x => glAll ps (gl p.1 p.2 x)

/-- Each merge of the run glues two vertices that are not adjacent at that point. -/
def ValidRun : Edges → List (Nat × Nat) → Prop
  | _, [] => True
  | es, p :: ps => (∀ g ∈ es, ¬ (g = (p.1, p.2) ∨ g = (p.2, p.1))) ∧
      ValidRun (mergeEdges es p.1 p.2) ps

theorem mergesEdges_eq (es : Edges) (ps : List (Nat × Nat)) :
    mergesEdges es ps = es.map (emap (glAll ps)) := by
  induction ps generalizing es with
  | nil =>
    show es = es.map (emap fun x => x)
    exact (List.map_id' es).symm
  | cons p ps ih =>
    show mergesEdges (mergeEdges es p.1 p.2) ps = _
    rw [ih, mergeEdges, List.map_map]
    rfl

theorem run_noloops {es : Edges} (hloop : ∀ g ∈ es, g.1 ≠ g.2) {ps : List (Nat × Nat)}
    (hrun : ValidRun es ps) : ∀ f ∈ mergesEdges es ps, f.1 ≠ f.2 := by
  induction ps generalizing es with
  | nil => exact hloop
  | cons p ps ih => exact ih (merge_noloops hloop hrun.1) hrun.2

/-- A valid run never sends both ends of an edge to the same vertex. -/
theorem run_hom {es : Edges} (hloop : ∀ g ∈ es, g.1 ≠ g.2) {ps : List (Nat × Nat)}
    (hrun : ValidRun es ps) : ∀ g ∈ es, glAll ps g.1 ≠ glAll ps g.2 := by
  intro g hg
  have h := run_noloops hloop hrun
  rw [mergesEdges_eq] at h
  exact h _ (List.mem_map.2 ⟨g, hg, rfl⟩)

/-! ## Pairs -/

/-- Two loop-free edges can both be colored properly. -/
theorem two_proper (e f : Nat × Nat) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    ∃ σ : Nat → Fin 3, σ e.1 ≠ σ e.2 ∧ σ f.1 ≠ σ f.2 := by
  by_cases hA : f.1 = e.1 ∨ f.2 = e.1
  · refine ⟨pin e.1, ?_, ?_⟩
    · rw [pin_self, pin_ne (Ne.symm he)]
      decide
    · rcases hA with h | h
      · have h2 : f.2 ≠ e.1 := fun h' => hf (h.trans h'.symm)
        rw [h, pin_self, pin_ne h2]
        decide
      · have h1 : f.1 ≠ e.1 := fun h' => hf (h'.trans h.symm)
        rw [h, pin_self, pin_ne h1]
        decide
  · have h1 : f.1 ≠ e.1 := fun h => hA (Or.inl h)
    have h2 : f.2 ≠ e.1 := fun h => hA (Or.inr h)
    refine ⟨fun x => pin e.1 x + 2 * pin f.1 x, ?_, ?_⟩
    · show pin e.1 e.1 + 2 * pin f.1 e.1 ≠ pin e.1 e.2 + 2 * pin f.1 e.2
      rw [pin_self, pin_ne (Ne.symm h1), pin_ne (Ne.symm he)]
      by_cases h3 : e.2 = f.1
      · rw [h3, pin_self]
        decide
      · rw [pin_ne h3]
        decide
    · show pin e.1 f.1 + 2 * pin f.1 f.1 ≠ pin e.1 f.2 + 2 * pin f.1 f.2
      rw [pin_ne h1, pin_self, pin_ne h2, pin_ne (Ne.symm hf)]
      decide

/-- **Pairs.** Tight at degree d gives, for any two edges e and f, the product
(y_{f.1} − y_{f.2})·(y_{e.1} − y_{e.2}) at degree d + 1 from the graph without both: remove e,
derive y_{e.1} − y_{e.2}, and drop f by multiplying by its difference. -/
theorem pair_of_tightU {d : Nat} (hd : 2 ≤ d) {es : Edges} (hloop : ∀ g ∈ es, g.1 ≠ g.2)
    (t : TightU d es) {e f : Nat × Nat} (he : e ∈ es) (hf : f ∈ es) :
    Derives (d + 1) (edgeEqs (delU (delU es e) f)) (.mul (Lin f.1 f.2) (Lin e.1 e.2)) := by
  have hL := t e he
  have hX : ∀ g ∈ delU es e, g ∈ delU (delU es e) f ∨ Same g (f.1, f.2) := by
    intro g hg
    by_cases hs : Same g (f.1, f.2)
    · exact Or.inr hs
    · exact Or.inl (mem_delU.2 ⟨hg, hs⟩)
  have hne : ∃ g, g ∈ delU (delU es e) f := by
    refine Classical.byContradiction fun hnone => ?_
    obtain ⟨σ, hσe, hσf⟩ := two_proper e f (hloop e he) (hloop f hf)
    have h0 := hL.sound σ fun s hs => by
      obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hs
      rcases hX g hg with h | h
      · exact absurd ⟨g, h⟩ hnone
      · rcases h with rfl | rfl
        · exact (eval_E σ f.1 f.2).2 hσf
        · exact (eval_E σ f.2 f.1).2 (Ne.symm hσf)
    apply hσe
    revert h0
    show σ e.1 + 2 * σ e.2 = 0 → σ e.1 = σ e.2
    generalize σ e.1 = A
    generalize σ e.2 = B
    revert A B
    decide
  exact drop_edge hd hX hne hL

/-! ## The budget -/

theorem map_nonempty {es : Edges} (ρ : Nat → Nat) (h : ∃ g, g ∈ es) :
    ∃ g, g ∈ es.map (emap ρ) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩⟩

/-- Graphs built from K4 by joins and renamings. k counts the renamings that cost a degree
along any branch of the construction: `rename` (any run of merges at once) costs one,
`mergeFree` (the weak cherry holds at the shared neighbours at the current degree 3 + k) costs
nothing, and `lift` lets a join take two graphs with different counts. -/
inductive BuiltM : Nat → Edges → Prop
  | base : BuiltM 0 k4
  | join {k : Nat} {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ : Nat} :
      BuiltM k es₁ → BuiltM k es₂ → (x₁, y₁) ∈ es₁ → (x₂, y₂) ∈ es₂ →
      BuiltM k (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) (vbound es₁))
  | rename {k : Nat} {es : Edges} (ρ : Nat → Nat) :
      BuiltM k es → (∀ g ∈ es, ρ g.1 ≠ ρ g.2) → BuiltM (k + 1) (es.map (emap ρ))
  | mergeFree {k : Nat} {es : Edges} {u v : Nat} :
      BuiltM k es → u ≠ v → (∀ g ∈ es, ¬ (g = (u, v) ∨ g = (v, u))) →
      (∀ a, a ≠ u → a ≠ v → Adj es a u → Adj es a v → WeakCherry (3 + k) es a u v) →
      BuiltM k (mergeEdges es u v)
  | lift {k : Nat} {es : Edges} : BuiltM k es → BuiltM (k + 1) es

/-- **Every such graph is tight at degree 3 + k**, loop-free, and has an edge. -/
theorem builtM_tight {k : Nat} {es : Edges} (h : BuiltM k es) :
    TightU (3 + k) es ∧ (∀ g ∈ es, g.1 ≠ g.2) ∧ (∃ g, g ∈ es) := by
  induction h with
  | base => exact ⟨k4_tightU, by decide, ⟨(0, 1), by decide⟩⟩
  | @join k es₁ es₂ x₁ y₁ x₂ y₂ _ _ he₁ he₂ ih₁ ih₂ =>
    have hoff : ∀ g ∈ es₁, g.1 < vbound es₁ ∧ g.2 < vbound es₁ := fun g hg => lt_vbound hg
    exact ⟨joinU_tight (by omega) he₁ he₂ hoff ih₁.2.1 ih₂.2.1 ih₁.1 ih₂.1,
      joinU_noloops he₁ hoff ih₁.2.1 ih₂.2.1, ⟨_, mem_joinU.2 (Or.inr (Or.inr rfl))⟩⟩
  | @rename k es ρ _ hρ ih =>
    refine ⟨rename_tight (d := 3 + k) (by omega) ρ hρ ih.1, fun f hf => ?_,
      map_nonempty ρ ih.2.2⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact hρ g hg
  | @mergeFree k es u v _ _ hnadj hw ih =>
    exact ⟨merge_tight_weak (by omega) ih.2.1 hnadj ih.1 hw, merge_noloops ih.2.1 hnadj,
      map_nonempty _ ih.2.2⟩
  | @lift k es _ ih =>
    exact ⟨tightU_lift ih.1 (by omega), ih.2.1, ih.2.2⟩

/-- **A run of merges is one costly renaming.** -/
theorem builtM_merges {k : Nat} {es : Edges} (h : BuiltM k es) {ps : List (Nat × Nat)}
    (hrun : ValidRun es ps) : BuiltM (k + 1) (mergesEdges es ps) := by
  rw [mergesEdges_eq]
  exact .rename _ h (run_hom (builtM_tight h).2.1 hrun)

/-- **With at most one costly renaming on any branch, degree 4 refutes it.** -/
theorem builtM1_refuted {es : Edges} (h : BuiltM 1 es) : Derives 4 (edgeEqs es) (.const 1) := by
  obtain ⟨t, -, g, hg⟩ := builtM_tight h
  exact refuted_of_tightU (by decide) t hg

/-- The graph, with its vertices below `vbound`. -/
def builtGraph (es : Edges) : Integrator.Graph := ⟨vbound es, ⟨es⟩⟩

/-- **The program says "no coloring"** at degree 4. -/
theorem builtM1_answer {es : Edges} (h : BuiltM 1 es) :
    PCCertSize.answerT (builtGraph es) 4 = true :=
  PCLink.answerT_complete' (builtGraph es) 4 (by decide)
    (fun _ he => (builtM_tight h).2.1 _ he) (fun _ he => lt_vbound he) (builtM1_refuted h)

/-- So the graph has no 3-coloring. -/
theorem builtM1_not_colorable {es : Edges} (h : BuiltM 1 es) :
    ¬ PCCert.Colorable (builtGraph es) :=
  PCCertSize.answerT_sound (builtGraph es) 4 (builtM1_answer h)

/-! ## Instances -/

theorem builtM_of_builtJ {es : Edges} (h : BuiltJ es) : BuiltM 0 es := by
  induction h with
  | base => exact .base
  | @join es₁ es₂ x₁ y₁ x₂ y₂ _ _ he₁ he₂ ih₁ ih₂ => exact .join ih₁ ih₂ he₁ he₂

/-- **Every run of merges of a graph built from K4 by joins**, however long, has one costly
renaming: degree 4 refutes it, and the program at degree 4 says so. -/
theorem builtJ_merges4 {es : Edges} (h : BuiltJ es) {ps : List (Nat × Nat)}
    (hrun : ValidRun es ps) : BuiltM 1 (mergesEdges es ps) :=
  builtM_merges (builtM_of_builtJ h) hrun

/-- A merge of a join of two copies of K4 is free. -/
theorem k4_join_free_merge {x₁ y₁ x₂ y₂ : Nat} (he₁ : (x₁, y₁) ∈ k4) (he₂ : (x₂, y₂) ∈ k4)
    {u v : Nat} (huv : u ≠ v)
    (hnadj : ∀ g ∈ joinU k4 (x₁, y₁) k4 (x₂, y₂) (vbound k4), ¬ (g = (u, v) ∨ g = (v, u))) :
    BuiltM 0 (mergeEdges (joinU k4 (x₁, y₁) k4 (x₂, y₂) (vbound k4)) u v) := by
  have hoff : ∀ g ∈ k4, g.1 < vbound k4 ∧ g.2 < vbound k4 := fun g hg => lt_vbound hg
  have S := setup_joinU he₁ he₂ hoff (by decide) (by decide)
  have hloop : ∀ f ∈ joinU k4 (x₁, y₁) k4 (x₂, y₂) (vbound k4), f.1 ≠ f.2 :=
    joinU_noloops he₁ hoff (by decide) (by decide)
  exact .mergeFree (.join .base .base he₁ he₂) huv hnadj fun a _ _ ha hb =>
    JoinWeak.weakCherries S k4_tightU k4_tightU k4_cherries k4_cherries hloop a u v huv ha hb

end PCHajosBudget
