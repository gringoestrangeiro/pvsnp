import PCTight

/-!
# Merges keep tightness where the cherry holds (proof, part one)

A merge glues a vertex v onto a vertex u it is not adjacent to. If u and v share a neighbour
a, the edges a–u and a–v become one edge a–u, and removing it removes both.

**The cherry at a with u and v (`CherryHolds`):** remove a–u and a–v, and the closed loop's
rules derive (y_a − y_u)·(y_a − y_v).

**Theorem (`merge_tight4`):** if a graph is tight at degree 4, u and v are not adjacent, and
the cherry holds at degree 4 at every neighbour u and v share, then the merged graph is tight
at degree 4.

* An edge with one original edge behind it: the old derivation, with v renamed to u.
* The edge that a–u and a–v both became: the cherry, renamed, reads (y_a − y_u)². Then
  (y_a − y_u)·(y_a − y_u)² = (y_a − y_u)³ = y_a − y_u, since t³ = t for every t in GF(3).

Edges are unordered here: removing an edge removes it both ways round (`delU`), since a merge
can turn (a, v) and (u, a) into the two orientations of one edge. `tightU_of_tight` connects
this to `PCTight.Tight` for graphs with no edge listed both ways round.

**Not covered here (part two):** that the cherries themselves survive joins and merges.
-/

namespace PCMerge

open PCTight

/-! ## Definitions -/

/-- Remove an edge, both ways round. -/
def delU (es : Edges) (e : Nat × Nat) : Edges := es.filter fun g => ¬ (g = e ∨ g = (e.2, e.1))

/-- **Tight at degree d**, edges unordered: for every edge a–b, removing it (both ways
round), degree d derives y_a − y_b. -/
def TightU (d : Nat) (es : Edges) : Prop :=
  ∀ e ∈ es, Derives d (edgeEqs (delU es e)) (Lin e.1 e.2)

/-- (y_a − y_u)·(y_a − y_v). -/
def Cherry (a u v : Nat) : Expr := .mul (Lin a u) (Lin a v)

/-- **The cherry at a with u and v**: removing a–u and a–v, degree d derives
(y_a − y_u)·(y_a − y_v). -/
def CherryHolds (d : Nat) (es : Edges) (a u v : Nat) : Prop :=
  Derives d (edgeEqs (delU (delU es (a, u)) (a, v))) (Cherry a u v)

/-- Glue v onto u. -/
def gl (u v : Nat) (x : Nat) : Nat := if x = v then u else x

/-- The merged graph: v replaced by u in every edge. Copies of an edge stay in the list, and
removing the edge removes them all. -/
def mergeEdges (es : Edges) (u v : Nat) : Edges := es.map (emap (gl u v))

/-- a and b are adjacent, either way round. -/
def Adj (es : Edges) (a b : Nat) : Prop := (a, b) ∈ es ∨ (b, a) ∈ es

/-! ## Lists -/

theorem mem_delU {es : Edges} {e g : Nat × Nat} :
    g ∈ delU es e ↔ g ∈ es ∧ ¬ (g = e ∨ g = (e.2, e.1)) := by
  simp only [delU, List.mem_filter, decide_eq_true_eq]

theorem delU_swap (es : Edges) (x y : Nat) : delU es (y, x) = delU es (x, y) := by
  unfold delU
  apply List.filter_congr
  intro g _
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  exact not_congr Or.comm

theorem edgeEqs_map (ρ : Nat → Nat) (es : Edges) :
    edgeEqs (es.map (emap ρ)) = (edgeEqs es).map (Expr.rename ρ) := by
  induction es with
  | nil => rfl
  | cons g es ih =>
    show E (ρ g.1) (ρ g.2) :: edgeEqs (es.map (emap ρ)) =
      Expr.rename ρ (E g.1 g.2) :: (edgeEqs es).map (Expr.rename ρ)
    rw [ih]
    rfl

theorem delU_merge (es : Edges) (u v : Nat) (f : Nat × Nat) :
    delU (mergeEdges es u v) f =
      (es.filter fun g => ¬ (emap (gl u v) g = f ∨ emap (gl u v) g = (f.2, f.1))).map
        (emap (gl u v)) := by
  simp only [delU, mergeEdges, List.filter_map]
  rfl

theorem adj_of {es : Edges} {g : Nat × Nat} (hg : g ∈ es) {a b : Nat}
    (h : g = (a, b) ∨ g = (b, a)) : Adj es a b := by
  rcases h with rfl | rfl
  · exact Or.inl hg
  · exact Or.inr hg

/-- Unordered tightness is ordinary tightness when no edge is listed both ways round. -/
theorem tightU_of_tight {d : Nat} {es : Edges} (t : Tight d es)
    (hrev : ∀ g ∈ es, (g.2, g.1) ∉ es) : TightU d es := by
  intro e he
  have h : delU es e = del es e := by
    unfold delU del
    apply List.filter_congr
    intro g hg
    have hne : g ≠ (e.2, e.1) := fun h => hrev e he (h ▸ hg)
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    exact ⟨fun h1 h2 => h1 (Or.inl h2), fun h1 h2 => h2.elim h1 hne⟩
  rw [h]
  exact t e he

/-! ## The gluing map -/

theorem gl_spec (u v x : Nat) : (x = v ∧ gl u v x = u) ∨ (x ≠ v ∧ gl u v x = x) := by
  unfold gl
  by_cases h : x = v
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg h⟩

set_option maxHeartbeats 4000000 in
/-- Two edges with the same image under the merge (either way round) are the same edge, or
they are a–u and a–v for a third vertex a. (A finite case check: 64 cases, each by `omega`.) -/
theorem merge_preimages {u v : Nat} {f g : Nat × Nat}
    (hf : f.1 ≠ f.2) (hg : g.1 ≠ g.2)
    (hfuv : ¬ (f = (u, v) ∨ f = (v, u))) (hguv : ¬ (g = (u, v) ∨ g = (v, u)))
    (himg : emap (gl u v) g = emap (gl u v) f ∨
      emap (gl u v) g = ((emap (gl u v) f).2, (emap (gl u v) f).1))
    (hne : ¬ (g = f ∨ g = (f.2, f.1))) :
    ∃ a, a ≠ u ∧ a ≠ v ∧
      (((f = (a, u) ∨ f = (u, a)) ∧ (g = (a, v) ∨ g = (v, a))) ∨
       ((f = (a, v) ∨ f = (v, a)) ∧ (g = (a, u) ∨ g = (u, a)))) := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨g1, g2⟩ := g
  simp only [emap, Prod.mk.injEq] at hf hg hfuv hguv himg hne ⊢
  have s1 := gl_spec u v f1
  have s2 := gl_spec u v f2
  have s3 := gl_spec u v g1
  have s4 := gl_spec u v g2
  obtain ⟨F1, e1⟩ : ∃ x, gl u v f1 = x := ⟨_, rfl⟩
  obtain ⟨F2, e2⟩ : ∃ x, gl u v f2 = x := ⟨_, rfl⟩
  obtain ⟨G1, e3⟩ : ∃ x, gl u v g1 = x := ⟨_, rfl⟩
  obtain ⟨G2, e4⟩ : ∃ x, gl u v g2 = x := ⟨_, rfl⟩
  rw [e1] at s1 himg
  rw [e2] at s2 himg
  rw [e3] at s3 himg
  rw [e4] at s4 himg
  clear e1 e2 e3 e4
  by_cases hf1 : f1 = u ∨ f1 = v
  · refine ⟨f2, ?_⟩
    rcases s1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases s2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases s3 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases s4 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases himg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · refine ⟨f1, ?_⟩
    rcases s1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases s2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases s3 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases s4 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases himg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- An edge other than a–u and a–v does not become a–u. -/
theorem not_image_au {u v a : Nat} (hau : a ≠ u) (hav : a ≠ v) {h : Nat × Nat}
    (h1 : ¬ (h = (a, u) ∨ h = (u, a))) (h2 : ¬ (h = (a, v) ∨ h = (v, a))) :
    ¬ (emap (gl u v) h = (a, u) ∨ emap (gl u v) h = (u, a)) := by
  obtain ⟨x, y⟩ := h
  simp only [emap, Prod.mk.injEq] at h1 h2 ⊢
  have sx := gl_spec u v x
  have sy := gl_spec u v y
  omega

/-- a–u and a–v (either way round) both become a–u. -/
theorem image_au {u v a : Nat} (hav : a ≠ v) {f : Nat × Nat}
    (h : (f = (a, u) ∨ f = (u, a)) ∨ (f = (a, v) ∨ f = (v, a))) :
    emap (gl u v) f = (a, u) ∨ emap (gl u v) f = (u, a) := by
  obtain ⟨x, y⟩ := f
  simp only [emap, Prod.mk.injEq] at h ⊢
  have sx := gl_spec u v x
  have sy := gl_spec u v y
  omega

/-! ## Two small derivations -/

/-- (y_a − y_b)² gives y_a − y_b at degree 3: (y_a − y_b)·(y_a − y_b)² = (y_a − y_b)³ =
y_a − y_b, since t³ = t in GF(3). -/
theorem lin_of_sq {d : Nat} {S : List Expr} (a b : Nat) (hd : 3 ≤ d)
    (h : Derives d S (.mul (Lin a b) (Lin a b))) : Derives d S (Lin a b) := by
  have hl : (Expr.mul (Lin a b) (Lin a b)).deg < d := by
    show (Lin a b).deg + (Lin a b).deg < d
    rw [deg_Lin]
    omega
  refine (Derives.lin 1 2 (Derives.mulv a h hl) (Derives.mulv b h hl)).congr (fun σ => ?_)
    (by rw [deg_Lin]; omega)
  simp only [Lin, Expr.eval]
  generalize σ a = A
  generalize σ b = B
  revert A B
  decide

/-- y_a − y_b gives y_b − y_a. -/
theorem lin_flip {d : Nat} {S : List Expr} {a b : Nat} (hd : 1 ≤ d)
    (h : Derives d S (Lin a b)) : Derives d S (Lin b a) := by
  refine (Derives.lin 2 0 h h).congr (fun σ => ?_) (by rw [deg_Lin]; omega)
  simp only [Lin, Expr.eval]
  generalize σ a = A
  generalize σ b = B
  revert A B
  decide

/-! ## The merge step -/

/-- The edge that a–u and a–v became: removing it from the merged graph, the cherry (renamed)
and t³ = t give y_a − y_u. -/
theorem cherry_route {d : Nat} (hd : 3 ≤ d) {es : Edges} {u v a : Nat} (huv : u ≠ v)
    (hau : a ≠ u) (hav : a ≠ v) (hc : CherryHolds d es a u v) :
    Derives d (edgeEqs (delU (mergeEdges es u v) (a, u))) (Lin a u) := by
  have e1 : gl u v a = a := if_neg hav
  have e2 : gl u v u = u := if_neg huv
  have e3 : gl u v v = u := if_pos rfl
  have hsq : Derives d ((edgeEqs (delU (delU es (a, u)) (a, v))).map (Expr.rename (gl u v)))
      (.mul (Lin a u) (Lin a u)) := by
    have h := hc.rename (gl u v)
    have hr : Expr.rename (gl u v) (Cherry a u v) = .mul (Lin a u) (Lin a u) := by
      show Expr.mul (Lin (gl u v a) (gl u v u)) (Lin (gl u v a) (gl u v v)) = _
      rw [e1, e2, e3]
    rw [hr] at h
    exact h
  rw [delU_merge, edgeEqs_map]
  refine (lin_of_sq a u hd hsq).mono ?_
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  refine List.mem_map.2 ⟨q', ?_, rfl⟩
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq'
  refine mem_edgeEqs.2 ⟨g, ?_, rfl⟩
  obtain ⟨hg', hgv⟩ := mem_delU.1 hg
  obtain ⟨hg'', hgu⟩ := mem_delU.1 hg'
  exact List.mem_filter.2 ⟨hg'', decide_eq_true (not_image_au hau hav hgu hgv)⟩

/-- **The merge step.** A graph tight at degree d (d ≥ 3), with u and v not adjacent and the
cherry holding at every neighbour they share, stays tight when v is glued onto u. -/
theorem merge_tight {d : Nat} (hd : 3 ≤ d) {es : Edges} {u v : Nat} (huv : u ≠ v)
    (hloop : ∀ g ∈ es, g.1 ≠ g.2) (hnadj : ∀ g ∈ es, ¬ (g = (u, v) ∨ g = (v, u)))
    (t : TightU d es)
    (hc : ∀ a, a ≠ u → a ≠ v → Adj es a u → Adj es a v → CherryHolds d es a u v) :
    TightU d (mergeEdges es u v) := by
  intro f' hf'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
  by_cases hcase : ∃ a, a ≠ u ∧ a ≠ v ∧ Adj es a u ∧ Adj es a v ∧
      (emap (gl u v) f = (a, u) ∨ emap (gl u v) f = (u, a))
  · -- the edge that a–u and a–v became: the cherry
    obtain ⟨a, hau, hav, hu, hv, hfa | hfa⟩ := hcase
    · rw [hfa]
      exact cherry_route hd huv hau hav (hc a hau hav hu hv)
    · rw [hfa]
      have h := cherry_route hd huv hau hav (hc a hau hav hu hv)
      rw [← delU_swap (mergeEdges es u v) a u] at h
      exact lin_flip (by omega) h
  · -- one original edge behind f': its old derivation, renamed
    rw [delU_merge, edgeEqs_map]
    refine ((t f hf).rename (gl u v)).mono ?_
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    refine List.mem_map.2 ⟨q', ?_, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq'
    refine mem_edgeEqs.2 ⟨g, ?_, rfl⟩
    obtain ⟨hg1, hg2⟩ := mem_delU.1 hg
    refine List.mem_filter.2 ⟨hg1, decide_eq_true ?_⟩
    intro himg
    obtain ⟨a, hau, hav, hpair⟩ :=
      merge_preimages (hloop f hf) (hloop g hg1) (hnadj f hf) (hnadj g hg1) himg hg2
    apply hcase
    rcases hpair with ⟨hfa, hga⟩ | ⟨hfa, hga⟩
    · exact ⟨a, hau, hav, adj_of hf hfa, adj_of hg1 hga, image_au hav (Or.inl hfa)⟩
    · exact ⟨a, hau, hav, adj_of hg1 hga, adj_of hf hfa, image_au hav (Or.inr hfa)⟩

/-- **At degree 4.** -/
theorem merge_tight4 {es : Edges} {u v : Nat} (huv : u ≠ v)
    (hloop : ∀ g ∈ es, g.1 ≠ g.2) (hnadj : ∀ g ∈ es, ¬ (g = (u, v) ∨ g = (v, u)))
    (t : TightU 4 es)
    (hc : ∀ a, a ≠ u → a ≠ v → Adj es a u → Adj es a v → CherryHolds 4 es a u v) :
    TightU 4 (mergeEdges es u v) :=
  merge_tight (by decide) huv hloop hnadj t hc

end PCMerge
