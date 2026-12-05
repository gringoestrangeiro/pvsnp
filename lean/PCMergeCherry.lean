import PCJoin
import PCCollapse

/-!
# The cherries after a merge

`PCMerge.merge_tight`: a merge keeps tightness at degree d when the cherry holds at degree d at
every neighbour the two merged vertices share. `PCJoin.joinU_cherries`: joins keep every cherry
at degree 4. This file does the cherries for merges.

* `cherries_of_tightU`: **tight at degree d gives every cherry at degree d + 1**, in any graph
  with no loops. Removing a–p, degree d derives y_a − y_p. That derivation may use a–q.
  Multiplying the whole derivation by y_a − y_q removes a–q, one degree up (`drop_edge`, built
  on `PCCollapse.drop_hyp`), since (y_a − y_q)·E(a,q) = t³ − t is zero at every point.
* `WeakCherry`: what a merge actually uses at a shared neighbour a. Remove a–u and a–v. Degree
  d derives some line that reads y_a − y_u once v is glued onto u. The cherry gives it
  (`weak_of_cherry`). `merge_tight_weak` is `PCMerge.merge_tight` with the weak cherry in place
  of the cherry.
* `merge_step3`: take a loop-free graph, tight at degree 3. Merge two non-adjacent vertices
  whose shared neighbours have the weak cherry at degree 3. The merged graph is tight at degree
  3 and loop-free, and every cherry of it holds at degree 4. That covers every cherry of the
  merged graph at once, whatever side its two edges came from.
* `builtJ_tight3`: every graph built from K4 by joins is tight at degree 3, so every cherry of
  it holds at degree 4 (`builtJ_cherries4`).
* `glue_weak`, `glue_weak'`, `JoinWeak.weakCherries`: at a join's glued vertex x, write
  A = y_x − y_y, B = y_x − y_z, P = y_x − y_p and Q = y_x − y_q. The line
  2·P·E(y,z) + A·(A·P) + B·(A·P) + B·(B·Q) is degree 3. Once q is glued onto p, it reads
  P·(2·E(y,z) + A² + AB + B²) = P, because E(y,z) = (B − A)² − 1 = A² + AB + B² − 1. So when two
  graphs are tight with every cherry at degree 3, every weak cherry of their join holds at
  degree 3.
* `join_merge3`, `k4_join_merge3`: such a join, followed by any one merge, is tight at degree 3,
  and every cherry of the result holds at degree 4. This covers every merge of a join of two
  copies of K4, the Moser spindle.

The cherry itself does not survive a join at degree 3. In the Moser spindle, the cherry at the
glued vertex with one neighbour from each side needs degree 4 (on paper, in key_step_notes.md).
The weak cherry is the part of it that a merge uses, and that part does survive.
-/

namespace PCMergeCherry

open PCTight PCMerge PCJoin

/-! ## Dropping an edge costs one degree -/

/-- (y_a − y_q)·E(a,q) is zero at every point: t·(t² − 1) = t³ − t. -/
theorem lin_mul_E (a q : Nat) (σ : Nat → Fin 3) :
    (Expr.mul (Lin a q) (E a q)).eval σ = 0 := by
  simp only [E, Lin, Expr.eval]
  generalize σ a = A
  generalize σ q = Q
  revert A Q
  decide

/-- **Dropping an edge.** Every edge of X is in X' or is a copy of a–q, either way round, and X'
has an edge. Then a derivation from X at degree d, multiplied by y_a − y_q, is a derivation from
X' at degree d + 1. -/
theorem drop_edge {d : Nat} (hd : 2 ≤ d) {X X' : Edges} {a q : Nat} {f : Expr}
    (hX : ∀ g ∈ X, g ∈ X' ∨ Same g (a, q)) (hne : ∃ g, g ∈ X')
    (h : Derives d (edgeEqs X) f) : Derives (d + 1) (edgeEqs X') (.mul (Lin a q) f) := by
  have hE : Derives d (E a q :: edgeEqs X') (E a q) :=
    .ax (List.mem_cons.2 (Or.inl rfl)) (by rw [deg_E]; exact hd)
  have h1 : Derives d (E a q :: edgeEqs X') f := by
    refine h.cut fun s hs => ?_
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hs
    rcases hX g hg with hg' | (rfl | rfl)
    · exact .ax (List.mem_cons.2 (Or.inr (mem_edgeEqs.2 ⟨g, hg', rfl⟩))) (by rw [deg_E]; exact hd)
    · exact hE
    · exact E_swap hd hE
  obtain ⟨g0, hg0⟩ := hne
  have hs : Derives (d + 1) (edgeEqs X') (E g0.1 g0.2) := ax_edge (by omega) hg0
  have hpq : Derives (d + 1) (edgeEqs X') (.mul (Lin a q) (E a q)) := by
    refine (Derives.lin 0 0 hs hs).congr (fun σ => ?_)
      (by show (Lin a q).deg + (E a q).deg ≤ d + 1; rw [deg_Lin, deg_E]; omega)
    rw [lin_mul_E]
    simp only [Expr.eval]
    generalize (E g0.1 g0.2).eval σ = Y
    revert Y
    decide
  exact PCCollapse.drop_hyp (Nat.le_of_eq (deg_Lin a q)) hpq h1

/-! ## Tight at degree d gives every cherry at degree d + 1 -/

/-- y_a = 1, every other vertex 0. -/
def pin (a x : Nat) : Fin 3 := if x = a then 1 else 0

theorem pin_self (a : Nat) : pin a a = 1 := if_pos rfl

theorem pin_ne {a x : Nat} (h : x ≠ a) : pin a x = 0 := if_neg h

/-- From copies of the edge a–q alone, nothing derives y_a − y_p (a ≠ p, a ≠ q): y_a = 1 with
every other vertex at 0 satisfies the edge and not y_a = y_p. -/
theorem not_only_edge {d : Nat} {X : Edges} {a p q : Nat} (hap : a ≠ p) (haq : a ≠ q)
    (hX : ∀ g ∈ X, Same g (a, q)) (h : Derives d (edgeEqs X) (Lin a p)) : False := by
  have h0 := h.sound (pin a) fun s hs => by
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hs
    rcases hX g hg with rfl | rfl
    · exact (eval_E (pin a) a q).2 (by rw [pin_self, pin_ne (Ne.symm haq)]; decide)
    · exact (eval_E (pin a) q a).2 (by rw [pin_self, pin_ne (Ne.symm haq)]; decide)
  have h1 : (Lin a p).eval (pin a) = 1 := by
    show pin a a + 2 * pin a p = 1
    rw [pin_self, pin_ne (Ne.symm hap)]
    decide
  rw [h1] at h0
  exact absurd h0 (by decide)

/-- **Tight at degree d gives every cherry at degree d + 1**, in any graph with no loops.
Removing a–p, degree d derives y_a − y_p; multiplying that derivation by y_a − y_q removes a–q,
and (y_a − y_q)·(y_a − y_p) is the cherry. -/
theorem cherries_of_tightU {d : Nat} (hd : 2 ≤ d) {es : Edges}
    (hloop : ∀ g ∈ es, g.1 ≠ g.2) (t : TightU d es) : Cherries (d + 1) es := by
  intro a p q _ hap haq
  have ne_of_adj : ∀ {b : Nat}, Adj es a b → a ≠ b := fun hb => by
    rcases hb with hb | hb
    · exact hloop _ hb
    · exact fun h => hloop _ hb h.symm
  have hL : Derives d (edgeEqs (delU es (a, p))) (Lin a p) := by
    rcases hap with h | h
    · exact t _ h
    · have h' := t _ h
      rw [delU_swap es a p] at h'
      exact lin_flip (by omega) h'
  have hX : ∀ g ∈ delU es (a, p), g ∈ delU (delU es (a, p)) (a, q) ∨ Same g (a, q) := by
    intro g hg
    by_cases hs : Same g (a, q)
    · exact Or.inr hs
    · exact Or.inl (mem_delU.2 ⟨hg, hs⟩)
  have hne : ∃ g, g ∈ delU (delU es (a, p)) (a, q) := by
    refine Classical.byContradiction fun hnone => ?_
    refine not_only_edge (X := delU es (a, p)) (ne_of_adj hap) (ne_of_adj haq)
      (fun g hg => ?_) hL
    rcases hX g hg with h | h
    · exact absurd ⟨g, h⟩ hnone
    · exact h
  have h4 := drop_edge hd hX hne hL
  unfold CherryHolds
  refine h4.congr (fun σ => ?_) (by rw [deg_Cherry]; omega)
  simp only [Cherry, Lin, Expr.eval]
  generalize σ a = A
  generalize σ p = P
  generalize σ q = Q
  revert A P Q
  decide

/-! ## The weak cherry is what a merge uses -/

/-- A merge of two non-adjacent vertices has no loops. -/
theorem merge_noloops {es : Edges} {u v : Nat} (hloop : ∀ g ∈ es, g.1 ≠ g.2)
    (hnadj : ∀ g ∈ es, ¬ (g = (u, v) ∨ g = (v, u))) :
    ∀ f ∈ mergeEdges es u v, f.1 ≠ f.2 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have h1 := hloop g hg
  have h2 := hnadj g hg
  obtain ⟨x, y⟩ := g
  simp only [emap, Prod.mk.injEq] at h1 h2 ⊢
  have sx := gl_spec u v x
  have sy := gl_spec u v y
  omega

/-- **The weak cherry** at a with u and v: removing a–u and a–v, degree d derives some line that
reads y_a − y_u once v is glued onto u. -/
def WeakCherry (d : Nat) (es : Edges) (a u v : Nat) : Prop :=
  ∃ F : Expr, Derives d (edgeEqs (delU (delU es (a, u)) (a, v))) F ∧
    ∀ σ, (F.rename (gl u v)).eval σ = (Lin a u).eval σ

/-- The cherry gives the weak cherry: (y_a − y_u)·(y_a − y_u)·(y_a − y_v) reads
(y_a − y_u)³ = y_a − y_u once v is glued onto u. -/
theorem weak_of_cherry {d : Nat} (hd : 3 ≤ d) {es : Edges} {a u v : Nat} (huv : u ≠ v)
    (hav : a ≠ v) (hc : CherryHolds d es a u v) : WeakCherry d es a u v := by
  refine ⟨.mul (Lin a u) (Cherry a u v), mulLin a u hc (by rw [deg_Cherry]; omega),
    fun σ => ?_⟩
  rw [Expr.eval_rename]
  have e1 : gl u v a = a := if_neg hav
  have e2 : gl u v u = u := if_neg huv
  have e3 : gl u v v = u := if_pos rfl
  simp only [Cherry, Lin, Expr.eval, e1, e2, e3]
  generalize σ a = A
  generalize σ u = U
  revert A U
  decide

/-- The edge that a–u and a–v became: removing it from the merged graph, the weak cherry,
renamed, gives y_a − y_u. -/
theorem weak_route {d : Nat} (hd : 1 ≤ d) {es : Edges} {u v a : Nat}
    (hau : a ≠ u) (hav : a ≠ v) (hw : WeakCherry d es a u v) :
    Derives d (edgeEqs (delU (mergeEdges es u v) (a, u))) (Lin a u) := by
  obtain ⟨F, hF, hFe⟩ := hw
  rw [delU_merge, edgeEqs_map]
  refine ((hF.rename (gl u v)).congr hFe (by rw [deg_Lin]; omega)).mono ?_
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  refine List.mem_map.2 ⟨q', ?_, rfl⟩
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq'
  refine mem_edgeEqs.2 ⟨g, ?_, rfl⟩
  obtain ⟨hg', hgv⟩ := mem_delU.1 hg
  obtain ⟨hg'', hgu⟩ := mem_delU.1 hg'
  exact List.mem_filter.2 ⟨hg'', decide_eq_true (not_image_au hau hav hgu hgv)⟩

/-- **The merge step with the weak cherry.** `PCMerge.merge_tight`, with the weak cherry at the
shared neighbours in place of the cherry. -/
theorem merge_tight_weak {d : Nat} (hd : 1 ≤ d) {es : Edges} {u v : Nat}
    (hloop : ∀ g ∈ es, g.1 ≠ g.2) (hnadj : ∀ g ∈ es, ¬ (g = (u, v) ∨ g = (v, u)))
    (t : TightU d es)
    (hw : ∀ a, a ≠ u → a ≠ v → Adj es a u → Adj es a v → WeakCherry d es a u v) :
    TightU d (mergeEdges es u v) := by
  intro f' hf'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
  by_cases hcase : ∃ a, a ≠ u ∧ a ≠ v ∧ Adj es a u ∧ Adj es a v ∧
      (emap (gl u v) f = (a, u) ∨ emap (gl u v) f = (u, a))
  · obtain ⟨a, hau, hav, hu, hv, hfa | hfa⟩ := hcase
    · rw [hfa]
      exact weak_route hd hau hav (hw a hau hav hu hv)
    · rw [hfa]
      have h := weak_route hd hau hav (hw a hau hav hu hv)
      rw [← delU_swap (mergeEdges es u v) a u] at h
      exact lin_flip hd h
  · rw [delU_merge, edgeEqs_map]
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

/-- **One merge, at degree 3.** A loop-free graph tight at degree 3, merged at two non-adjacent
vertices whose shared neighbours have the weak cherry at degree 3, is tight at degree 3 and
loop-free, and every cherry of it holds at degree 4. -/
theorem merge_step3 {es : Edges} {u v : Nat}
    (hloop : ∀ g ∈ es, g.1 ≠ g.2) (hnadj : ∀ g ∈ es, ¬ (g = (u, v) ∨ g = (v, u)))
    (t : TightU 3 es)
    (hw : ∀ a, a ≠ u → a ≠ v → Adj es a u → Adj es a v → WeakCherry 3 es a u v) :
    TightU 3 (mergeEdges es u v) ∧ Cherries 4 (mergeEdges es u v) ∧
      (∀ f ∈ mergeEdges es u v, f.1 ≠ f.2) := by
  have t' := merge_tight_weak (by decide) hloop hnadj t hw
  have hl' := merge_noloops hloop hnadj
  exact ⟨t', cherries_of_tightU (by decide) hl' t', hl'⟩

/-! ## Graphs built from K4 by joins -/

/-- **Every graph built from K4 by joins is tight at degree 3.** -/
theorem builtJ_tight3 {es : Edges} (h : BuiltJ es) :
    TightU 3 es ∧ (∀ g ∈ es, g.1 ≠ g.2) := by
  induction h with
  | base => exact ⟨k4_tightU, by decide⟩
  | @join es₁ es₂ x₁ y₁ x₂ y₂ _ _ he₁ he₂ ih₁ ih₂ =>
    have hoff : ∀ g ∈ es₁, g.1 < vbound es₁ ∧ g.2 < vbound es₁ := fun g hg => lt_vbound hg
    exact ⟨joinU_tight (by decide) he₁ he₂ hoff ih₁.2 ih₂.2 ih₁.1 ih₂.1,
      joinU_noloops he₁ hoff ih₁.2 ih₂.2⟩

/-- Every cherry of a graph built from K4 by joins holds at degree 4, straight from tightness
at degree 3. -/
theorem builtJ_cherries4 {es : Edges} (h : BuiltJ es) : Cherries 4 es :=
  cherries_of_tightU (by decide) (builtJ_tight3 h).2 (builtJ_tight3 h).1

/-! ## The weak cherry at a join's glued vertex -/

/-- **The weak cherry at the glued vertex, at degree 3** (q glued onto p). With A = y_x − y_y,
B = y_x − y_z, P = y_x − y_p, Q = y_x − y_q: from A·P, B·Q and the edge y–z, degree 3 derives
2·P·E(y,z) + A·(A·P) + B·(A·P) + B·(B·Q), which reads P once q is glued onto p. -/
theorem glue_weak {S : List Expr} (x y z p q : Nat) (hx : x ≠ q) (hy : y ≠ q) (hz : z ≠ q)
    (hpq : p ≠ q)
    (h1 : Derives 3 S (Cherry x y p)) (h2 : Derives 3 S (Cherry x z q))
    (hE : Derives 3 S (E y z)) :
    ∃ F : Expr, Derives 3 S F ∧ ∀ σ, (F.rename (gl p q)).eval σ = (Lin x p).eval σ := by
  have T1 := mulLin x p hE (Nat.le_of_eq (by rw [deg_E]))
  have T2 := mulLin x y h1 (Nat.le_of_eq (by rw [deg_Cherry]))
  have T3 := mulLin x z h1 (Nat.le_of_eq (by rw [deg_Cherry]))
  have T4 := mulLin x z h2 (Nat.le_of_eq (by rw [deg_Cherry]))
  refine ⟨_, Derives.lin 1 1 (Derives.lin 2 1 T1 T2) (Derives.lin 1 1 T3 T4), fun σ => ?_⟩
  rw [Expr.eval_rename]
  have ex : gl p q x = x := if_neg hx
  have ey : gl p q y = y := if_neg hy
  have ez : gl p q z = z := if_neg hz
  have ep : gl p q p = p := if_neg hpq
  have eq : gl p q q = p := if_pos rfl
  simp only [Cherry, E, Lin, Expr.eval, ex, ey, ez, ep, eq]
  generalize σ x = X
  generalize σ y = Y
  generalize σ z = Z
  generalize σ p = P
  revert X Y Z P
  decide

/-- The same, the other way round (p glued onto q): 2·Q·E(y,z) + B·(B·Q) + A·(B·Q) + A·(A·P)
reads Q. -/
theorem glue_weak' {S : List Expr} (x y z p q : Nat) (hx : x ≠ p) (hy : y ≠ p) (hz : z ≠ p)
    (hqp : q ≠ p)
    (h1 : Derives 3 S (Cherry x y p)) (h2 : Derives 3 S (Cherry x z q))
    (hE : Derives 3 S (E y z)) :
    ∃ F : Expr, Derives 3 S F ∧ ∀ σ, (F.rename (gl q p)).eval σ = (Lin x q).eval σ := by
  have T1 := mulLin x q hE (Nat.le_of_eq (by rw [deg_E]))
  have T2 := mulLin x z h2 (Nat.le_of_eq (by rw [deg_Cherry]))
  have T3 := mulLin x y h2 (Nat.le_of_eq (by rw [deg_Cherry]))
  have T4 := mulLin x y h1 (Nat.le_of_eq (by rw [deg_Cherry]))
  refine ⟨_, Derives.lin 1 1 (Derives.lin 2 1 T1 T2) (Derives.lin 1 1 T3 T4), fun σ => ?_⟩
  rw [Expr.eval_rename]
  have ex : gl q p x = x := if_neg hx
  have ey : gl q p y = y := if_neg hy
  have ez : gl q p z = z := if_neg hz
  have eq : gl q p q = q := if_neg hqp
  have ep : gl q p p = q := if_pos rfl
  simp only [Cherry, E, Lin, Expr.eval, ex, ey, ez, eq, ep]
  generalize σ x = X
  generalize σ y = Y
  generalize σ z = Z
  generalize σ q = Q
  revert X Y Z Q
  decide

theorem delU_comm (es : Edges) (e f : Nat × Nat) :
    delU (delU es e) f = delU (delU es f) e := by
  unfold delU
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro g _
  rw [Bool.and_comm]

namespace JoinWeak

variable {es₁ es₂ H : Edges} {x₁ y₁ x₂ y₂ off : Nat} {ρ : Nat → Nat}
  (S : Setup es₁ es₂ H x₁ y₁ x₂ y₂ off ρ)

include S

/-- At the glued vertex, one edge from each graph: the weak cherry both ways round, at degree 3,
from both graphs' cherries at x and the new edge (`PCJoin.Setup.case_GC` builds the same three
lines). -/
theorem weak_GC (c₁ : Cherries 3 es₁) (c₂ : Cherries 3 es₂)
    {a p q : Nat} {g k' : Nat × Nat}
    (hg : g ∈ delU es₁ (x₁, y₁)) (hga : Same g (a, p))
    (hk' : k' ∈ delU es₂ (x₂, y₂)) (hka' : Same (emap ρ k') (a, q)) :
    WeakCherry 3 H a p q ∧ WeakCherry 3 H a q p := by
  have lp := S.low_of_same hg hga
  obtain ⟨hk'e, hk'ne⟩ := mem_delU.1 hk'
  obtain ⟨q', ha, hq, hkq⟩ : ∃ q', a = x₁ ∧ ρ q' = q ∧ Same k' (x₂, q') := by
    rcases same_ends hka' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : ρ k'.1 = a := h1
      have e2 : ρ k'.2 = q := h2
      have hx : k'.1 = x₂ := S.ρ_low (by rw [e1]; exact lp.1)
      refine ⟨k'.2, ?_, e2, Or.inl (Prod.ext hx rfl)⟩
      rw [← e1, hx, S.ρx]
    · have e1 : ρ k'.1 = q := h1
      have e2 : ρ k'.2 = a := h2
      have hx : k'.2 = x₂ := S.ρ_low (by rw [e2]; exact lp.1)
      refine ⟨k'.1, ?_, e1, Or.inr (Prod.ext rfl hx)⟩
      rw [← e2, hx, S.ρx]
  subst a q
  have hq'x : q' ≠ x₂ := fun h => S.hl₂ k' hk'e (by
    rcases same_ends hkq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega)
  have hq'y : y₂ ≠ q' := fun h => hk'ne (by subst h; exact hkq)
  have hpy : y₁ ≠ p := fun h => (mem_delU.1 hg).2 (by subst h; exact hga)
  have hxp : x₁ ≠ p := fun h => S.hl₁ g (mem_delU.1 hg).1 (by
    rcases same_ends hga with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega)
  have hqb : off ≤ ρ q' := S.ρbig q' hq'x
  have hzb : off ≤ ρ y₂ := S.z_big
  have hzq : ρ y₂ ≠ ρ q' := fun h => hq'y (S.ρinj _ _ h)
  have hx1 : x₁ < off := S.x₁_lt
  have hpl : p < off := lp.2
  have hlow : (x₁, p).1 < off ∧ (x₁, p).2 < off := lp
  -- the cherry of G₁ at x₁ with y₁ and p
  have C1 : Derives 3 (edgeEqs (delU (delU H (x₁, p)) (x₁, ρ q'))) (Cherry x₁ y₁ p) := by
    refine (c₁ x₁ y₁ p hpy (Or.inl S.he₁) (adj_of_same (mem_delU.1 hg).1 hga)).mono
      (edgeEqs_sub fun f hf => ?_)
    obtain ⟨hfe, hf1, hfp⟩ := mem_delU2.1 hf
    exact mem_delU2.2 ⟨S.mem_g1 (mem_delU.2 ⟨hfe, hf1⟩), hfp,
      low_ne_high (S.hoff f hfe) (Or.inr hqb)⟩
  -- the cherry of G₂ at x₂ with y₂ and q', renamed
  have C2 : Derives 3 (edgeEqs (delU (delU H (x₁, p)) (x₁, ρ q')))
      (Cherry x₁ (ρ y₂) (ρ q')) := by
    have h := (c₂ x₂ y₂ q' hq'y (Or.inl S.he₂) (adj_of_same hk'e hkq)).rename ρ
    have hr : Expr.rename ρ (Cherry x₂ y₂ q') = Cherry x₁ (ρ y₂) (ρ q') := by
      show Cherry (ρ x₂) (ρ y₂) (ρ q') = _
      rw [S.ρx]
    rw [hr] at h
    refine h.mono fun r hr' => ?_
    obtain ⟨f, hf, rfl⟩ := mem_edgeEqs_rename hr'
    obtain ⟨hfe, hf2, hfq⟩ := mem_delU2.1 hf
    refine mem_edgeEqs.2 ⟨emap ρ f, mem_delU2.2 ⟨S.mem_copy (mem_delU.2 ⟨hfe, hf2⟩),
      fun h => S.copy_ne_low hfe hlow (same_comm h), fun h => hfq ?_⟩, rfl⟩
    refine S.copy_same (k' := (x₂, q')) ?_
    show Same (emap ρ f) (ρ x₂, ρ q')
    rw [S.ρx]
    exact h
  -- the new edge y₁–z
  have hE : Derives 3 (edgeEqs (delU (delU H (x₁, p)) (x₁, ρ q'))) (E y₁ (ρ y₂)) :=
    ax_edge (g := (y₁, ρ y₂)) (by decide) (mem_delU2.2 ⟨S.mem_new,
      fun h => S.new_ne_low hlow (same_comm h),
      fun h => S.new_ne_copy (x₂, q') (by
        show Same (ρ x₂, ρ q') (y₁, ρ y₂)
        rw [S.ρx]
        exact same_comm h)⟩)
  constructor
  · exact glue_weak x₁ y₁ (ρ y₂) p (ρ q') (by omega) (Ne.symm (S.ρ_ne_y₁ q')) hzq (by omega)
      C1 C2 hE
  · obtain ⟨F, hF, hFe⟩ := glue_weak' x₁ y₁ (ρ y₂) p (ρ q') hxp hpy (by omega) (by omega)
      C1 C2 hE
    refine ⟨F, ?_, hFe⟩
    rw [delU_comm]
    exact hF

/-- **Every weak cherry of the join holds at degree 3**, when both graphs are tight with every
cherry at degree 3: the glued vertex by `weak_GC`, every other cherry by the join's own cherry
cases at degree 3. -/
theorem weakCherries (t₁ : TightU 3 es₁) (t₂ : TightU 3 es₂) (c₁ : Cherries 3 es₁)
    (c₂ : Cherries 3 es₂) (hloop : ∀ f ∈ H, f.1 ≠ f.2) :
    ∀ a u v, u ≠ v → Adj H a u → Adj H a v → WeakCherry 3 H a u v := by
  intro a p q hpq hap haq
  have hav : a ≠ q := by
    rcases haq with h | h
    · exact hloop _ h
    · exact fun e => hloop _ h e.symm
  have w := fun (hc : CherryHolds 3 H a p q) => weak_of_cherry (Nat.le_refl 3) hpq hav hc
  rcases S.adj_cases hap with ⟨g, hg, hga⟩ | ⟨k, hk, hka⟩ | hna <;>
    rcases S.adj_cases haq with ⟨g', hg', hga'⟩ | ⟨k', hk', hka'⟩ | hna'
  · exact w (S.case_GG (by decide) t₂ c₁ hpq hg hga hg' hga')
  · exact (weak_GC S c₁ c₂ hg hga hk' hka').1
  · exact w (S.case_GN (by decide) t₂ c₁ hg hga hna')
  · exact (weak_GC S c₁ c₂ hg' hga' hk hka).2
  · exact w (S.case_CC (by decide) t₁ c₂ hpq hk hka hk' hka')
  · exact w (S.case_CN (by decide) t₁ c₂ hk hka hna')
  · exact w (cherry_symm (by decide) (S.case_GN (by decide) t₂ c₁ hg' hga' hna))
  · exact w (cherry_symm (by decide) (S.case_CN (by decide) t₁ c₂ hk' hka' hna))
  · exfalso
    have hy := S.ρ_ne_y₁ y₂
    rcases same_ends hna with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases same_ends hna' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only at h1 h2 h3 h4 <;> omega

end JoinWeak

/-! ## A join, then one merge -/

/-- **A join, then any one merge, at degree 3.** Join two loop-free graphs that are tight with
every cherry at degree 3, then glue v onto u, for any two different non-adjacent vertices of the
join. The result is tight at degree 3 and loop-free, and every cherry of it holds at degree 4. -/
theorem join_merge3 {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    (he₁ : (x₁, y₁) ∈ es₁) (he₂ : (x₂, y₂) ∈ es₂)
    (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2) (hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2)
    (t₁ : TightU 3 es₁) (t₂ : TightU 3 es₂) (c₁ : Cherries 3 es₁) (c₂ : Cherries 3 es₂)
    {u v : Nat} (huv : u ≠ v)
    (hnadj : ∀ g ∈ joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off, ¬ (g = (u, v) ∨ g = (v, u))) :
    TightU 3 (mergeEdges (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off) u v) ∧
      Cherries 4 (mergeEdges (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off) u v) ∧
      (∀ f ∈ mergeEdges (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off) u v, f.1 ≠ f.2) := by
  have S := setup_joinU he₁ he₂ hoff hl₁ hl₂
  have hloop : ∀ f ∈ joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off, f.1 ≠ f.2 :=
    joinU_noloops he₁ hoff hl₁ hl₂
  have t := joinU_tight (by decide) he₁ he₂ hoff hl₁ hl₂ t₁ t₂
  exact merge_step3 hloop hnadj t fun a _ _ hu hv =>
    JoinWeak.weakCherries S t₁ t₂ c₁ c₂ hloop a u v huv hu hv

/-- **Every merge of a join of two copies of K4** (the Moser spindle) is tight at degree 3, and
every cherry of it holds at degree 4. -/
theorem k4_join_merge3 {x₁ y₁ x₂ y₂ : Nat} (he₁ : (x₁, y₁) ∈ k4) (he₂ : (x₂, y₂) ∈ k4)
    {u v : Nat} (huv : u ≠ v)
    (hnadj : ∀ g ∈ joinU k4 (x₁, y₁) k4 (x₂, y₂) (vbound k4), ¬ (g = (u, v) ∨ g = (v, u))) :
    TightU 3 (mergeEdges (joinU k4 (x₁, y₁) k4 (x₂, y₂) (vbound k4)) u v) ∧
      Cherries 4 (mergeEdges (joinU k4 (x₁, y₁) k4 (x₂, y₂) (vbound k4)) u v) := by
  have r := join_merge3 he₁ he₂ (fun g hg => lt_vbound hg) (by decide) (by decide)
    k4_tightU k4_tightU k4_cherries k4_cherries huv hnadj
  exact ⟨r.1, r.2.1⟩

end PCMergeCherry
