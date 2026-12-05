import PCLinkSem

/-!
# Program link: the loop finds everything the rules derive

**`answerT_complete`.** For a graph G with no loops whose edges have both ends below G.n, at
any degree d ≥ 2: if `PCTight.Derives d (edgeEqs G) 1` (the rules derive 1 = 0 from G's edge
equations at degree d), then `answerT G d = true` (the program says "no coloring", through the
checker, with the certificate it writes). With `PCCertSize.answerT_sound` (the converse), the
program's answer is exactly the rules' answer.

The one assumption about the program's set-up is `ColFacts`: the columns are the reduced
monomials of degree 1 to d in vertices below n, each once, sorted by degree, and `indexOf`
finds each one. Those are facts about `columns` and `indexOf` alone; they are proved
separately.

How it goes:
1. `closure_found`: if the loop ended without finding 0 = r, its final state is good, every
   edge line is in the span of its pivots, and so is y_v·P for every pivot P of degree below d
   and every v < n: each such pivot is queued, and the queue (one line per column) fits in the
   fuel C. Then everything the rules derive, renamed into variables below n, is a combination
   of the pivots (`PCLinkSem`), and so is 1, which echelon rules out.
2. Replaying the loop's steps rebuilds its lines, and its last line is 0 = r with r ≠ 0, so
   `check` accepts the certificate.
-/

namespace PCLink

open PCCert PCCertSize
open Integrator (Graph Mono monoMul monoDeg)
open PCTight (Expr)

/-- What the program needs from its columns and their index. -/
structure ColFacts (n d : Nat) (cols : Array Mono) (idx : Std.HashMap Mono Nat) : Prop where
  good : GoodCols n cols
  complete : ∀ m, ValidMono m → m ≠ [] → VarsIn 0 n m → monoDeg m ≤ d →
    ∃ t, ∃ h : t < cols.size, cols[t] = m
  sorted : ∀ s t (hst : s ≤ t) (ht : t < cols.size),
    monoDeg (cols[s]'(Nat.lt_of_le_of_lt hst ht)) ≤ monoDeg cols[t]
  find : ∀ t (h : t < cols.size), findCol cols idx cols[t] = some t

theorem ColFacts.find_mono {n d : Nat} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    (hcf : ColFacts n d cols idx) {m : Mono} (hv : ValidMono m) (hne : m ≠ [])
    (hvars : VarsIn 0 n m) (hdeg : monoDeg m ≤ d) :
    ∃ j, j < cols.size ∧ findCol cols idx m = some j := by
  obtain ⟨t, ht, hcol⟩ := hcf.complete m hv hne hvars hdeg
  exact ⟨t, ht, by rw [← hcol]; exact hcf.find t ht⟩

theorem valid_single (v e : Nat) (he : e = 1 ∨ e = 2) : ValidMono [(v, e)] :=
  ⟨List.pairwise_singleton _ _, by intro p hp; rcases List.mem_singleton.1 hp with rfl; exact he⟩

theorem vars_single {n v e : Nat} (hv : v < n) : VarsIn 0 n [(v, e)] := by
  intro p hp
  rcases List.mem_singleton.1 hp with rfl
  exact ⟨Nat.zero_le _, hv⟩

/-! ## With the column facts, edge and product lines exist -/

theorem edgeLine_exists {n d : Nat} {G : Graph} {cols : Array Mono}
    {idx : Std.HashMap Mono Nat} (hcf : ColFacts n d cols idx) (hd : 2 ≤ d) {e a b : Nat}
    (he : G.edges[e]? = some (a, b)) (hab : a ≠ b) (ha : a < n) (hb : b < n) :
    ∃ L, edgeLine G cols idx e = some L := by
  have hmin : min a b < max a b := by omega
  obtain ⟨j1, hj1, hf1⟩ := hcf.find_mono (m := [(min a b, 2)]) (valid_single _ _ (Or.inr rfl))
    (by simp) (vars_single (by omega)) (by rw [monoDeg_cons, monoDeg_nil]; simp only; omega)
  obtain ⟨j2, hj2, hf2⟩ := hcf.find_mono (m := [(min a b, 1), (max a b, 1)])
    ⟨List.pairwise_cons.2 ⟨fun q hq => by
        rcases List.mem_singleton.1 hq with rfl
        exact hmin, List.pairwise_singleton _ _⟩,
      by
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact Or.inl rfl
        · rcases List.mem_singleton.1 hp with rfl
          exact Or.inl rfl⟩
    (by simp)
    (by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨Nat.zero_le _, by simp only; omega⟩
      · rcases List.mem_singleton.1 hp with rfl
        exact ⟨Nat.zero_le _, by simp only; omega⟩)
    (by rw [monoDeg_cons, monoDeg_cons, monoDeg_nil]; simp only; omega)
  obtain ⟨j3, hj3, hf3⟩ := hcf.find_mono (m := [(max a b, 2)]) (valid_single _ _ (Or.inr rfl))
    (by simp) (vars_single (by omega)) (by rw [monoDeg_cons, monoDeg_nil]; simp only; omega)
  refine ⟨⟨(addF (addF (unitF j1) (unitF j2)) (unitF j3)).1,
    (addF (addF (unitF j1) (unitF j2)) (unitF j3)).2, 1⟩, ?_⟩
  unfold edgeLine
  simp only [Option.bind_eq_bind, he, Option.bind_some, hf1, hf2, hf3]
  rw [if_pos ⟨hj1, hj2, hj3⟩]
  rfl

theorem mulForm_exists {n d : Nat} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    (hcf : ColFacts n d cols idx) {v : Nat} (hv : v < n) {P : Line} {D : Nat} (hD : D < d)
    (hlow : ∀ t (h : t < cols.size), Cert.coef3 P.p P.q t % 3 ≠ 0 → monoDeg cols[t] ≤ D) :
    ∀ m, m ≤ cols.size → ∃ f, mulForm cols idx v P m = some f := by
  intro m
  induction m with
  | zero => intro _; exact ⟨_, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨acc, hacc⟩ := ih (by omega)
    have hmC : m < cols.size := by omega
    by_cases hc : Cert.coef3 P.p P.q m % 3 = 0
    · refine ⟨acc, ?_⟩
      simp only [mulForm, Option.bind_eq_bind, hacc, Option.bind_some, hc, ↓reduceIte]
      rfl
    · have hcol := hcf.good.valid m hmC
      have hdm := hlow m hmC hc
      obtain ⟨j, hj, hfj⟩ := hcf.find_mono (m := monoMul [(v, 1)] cols[m])
        (monoMul_valid _ _ (valid_single _ _ (Or.inl rfl)) hcol.1)
        (monoMul_ne_nil (by simp))
        (monoMul_vars (vars_single hv) hcol.2)
        (by
          have := monoMul_deg [(v, 1)] cols[m]
          rw [monoDeg_cons, monoDeg_nil] at this
          simp only at this
          omega)
      refine ⟨addF acc (scaleF (Cert.coef3 P.p P.q m % 3) (unitF j)), ?_⟩
      simp only [mulForm, Option.bind_eq_bind, hacc, Option.bind_some, hc, ↓reduceIte,
        getD_col hmC, hfj]
      rw [if_pos ⟨hj, hmC⟩]
      rfl

theorem mulLine_exists {n d : Nat} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    (hcf : ColFacts n d cols idx) (hd : 1 ≤ d) {v : Nat} (hv : v < n) {P : Line} {D : Nat}
    (hD : D < d)
    (hlow : ∀ t (h : t < cols.size), Cert.coef3 P.p P.q t % 3 ≠ 0 → monoDeg cols[t] ≤ D) :
    ∃ M, mulLine cols idx v P = some M := by
  obtain ⟨f, hf⟩ := mulForm_exists hcf hv hD hlow cols.size (Nat.le_refl _)
  obtain ⟨j0, hj0, hf0⟩ := hcf.find_mono (m := [(v, 1)]) (valid_single _ _ (Or.inl rfl))
    (by simp) (vars_single hv) (by rw [monoDeg_cons, monoDeg_nil]; simp only; omega)
  unfold mulLine
  simp only [Option.bind_eq_bind, hf, Option.bind_some]
  by_cases hr : P.r % 3 = 0
  · simp only [hr, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [hr, ↓reduceIte, hf0, Option.bind_some, hj0]
    exact ⟨_, rfl⟩

/-! ## The start state, and renaming variables below n -/

theorem good_init (C d : Nat) (degOf : Array Nat) :
    Good C d degOf ⟨#[], #[], Array.replicate C none, #[], false⟩ := by
  have hnone : ∀ (k j : Nat), (Array.replicate C (none : Option Nat))[k]? ≠ some (some j) := by
    intro k j h
    rw [Array.getElem?_replicate] at h
    split at h <;> simp at h
  refine ⟨⟨Array.size_replicate, fun k j h => absurd h (hnone k j),
      fun k j h => absurd h (hnone k j), fun k j h => absurd h (hnone k j),
      fun k j h => absurd h (hnone k j)⟩,
    fun i h => absurd h (by simp), fun i h => absurd h (by simp),
    fun t h => absurd h (by simp), fun k j h => absurd h (hnone k j), by simp⟩

/-- Every variable at or above n renamed to 0. -/
def lowVar (n v : Nat) : Nat := if v < n then v else 0

theorem lowVar_lt {n : Nat} (hn : 0 < n) (v : Nat) : lowVar n v < n := by
  unfold lowVar
  split <;> omega

theorem lowVar_id {n v : Nat} (hv : v < n) : lowVar n v = v := by
  unfold lowVar
  rw [if_pos hv]

/-- **The rules, inside the span.** If the axioms (renamed) are combinations of the pivots, and
combinations of degree below d stay combinations after multiplying by any y_v (v < n), then
everything the rules derive is, renamed, a combination of the pivots. -/
theorem derives_spanRep {n d : Nat} {cols : Array Mono} {piv : Piv} {S : List Expr}
    (ρ : Nat → Nat) (hρ : ∀ v, ρ v < n)
    (hax : ∀ q ∈ S, SpanRep cols piv (q.rename ρ))
    (hmul : ∀ p : Expr, VarsLt n p → p.deg < d → SpanRep cols piv p → ∀ v, v < n →
      SpanRep cols piv (.mul (.var v) p))
    {p : Expr} (h : PCTight.Derives d S p) : SpanRep cols piv (p.rename ρ) := by
  induction h with
  | ax hm _ => exact hax _ hm
  | lin a b _ _ ihp ihq => exact spanRep_lin a b ihp ihq
  | mulv v _ hlt ih =>
    exact hmul _ (varsLt_rename hρ _) (by rw [Expr.deg_rename]; exact hlt) ih (ρ v) (hρ v)
  | congr _ hf _ ih =>
    exact spanRep_congr ih (fun σ => by rw [Expr.eval_rename, Expr.eval_rename]; exact hf _)

/-- The edge equations are combinations of the pivots when every edge line is in their span. -/
theorem edges_spanRep {G : Graph} {d : Nat} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {piv : Piv} (hcf : ColFacts G.n d cols idx) (hd : 2 ≤ d)
    (hloop : ∀ e ∈ G.edges.toList, e.1 ≠ e.2)
    (hvert : ∀ e ∈ G.edges.toList, e.1 < G.n ∧ e.2 < G.n)
    (hE : ∀ e, e < G.edges.size → ∀ L, edgeLine G cols idx e = some L →
      InSpan cols.size piv L) :
    ∀ q ∈ PCTight.edgeEqs G.edges.toList, SpanRep cols piv (q.rename (lowVar G.n)) := by
  intro q hq
  obtain ⟨g, hg, rfl⟩ := PCTight.mem_edgeEqs.1 hq
  obtain ⟨a, b⟩ := g
  obtain ⟨ha, hb⟩ := hvert (a, b) hg
  have hab := hloop (a, b) hg
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hg
  have he : G.edges[i]? = some (a, b) := by
    rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, hgi]
  obtain ⟨L, hL⟩ := edgeLine_exists hcf hd he hab ha hb
  have hren : (PCTight.E a b).rename (lowVar G.n) = PCTight.E a b := by
    show PCTight.E (lowVar G.n a) (lowVar G.n b) = PCTight.E a b
    rw [lowVar_id ha, lowVar_id hb]
  show SpanRep cols piv ((PCTight.E a b).rename (lowVar G.n))
  rw [hren]
  exact spanRep_line (hE i (by simpa using hi) L hL) (fun σ => (edge_lval hL he σ).symm)

/-! ## The loop finds 0 = r -/

/-- **Closure.** When the rules refute G at degree d, the loop finds 0 = r. -/
theorem closure_found {G : Graph} {d : Nat} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {degOf : Array Nat} (hd : 2 ≤ d) (hcf : ColFacts G.n d cols idx)
    (hdeg : ∀ t (h : t < cols.size), degOf[t]? = some (monoDeg cols[t]))
    (hloop : ∀ e ∈ G.edges.toList, e.1 ≠ e.2)
    (hvert : ∀ e ∈ G.edges.toList, e.1 < G.n ∧ e.2 < G.n)
    (hD : PCTight.Derives d (PCTight.edgeEqs G.edges.toList) (.const 1)) :
    (queuePhase G cols idx degOf d G.n cols.size 0
      (edgesPhase G cols idx degOf d (List.range G.edges.size)
        ⟨#[], #[], Array.replicate cols.size none, #[], false⟩)).found = true := by
  -- with no vertices there are no edges, and the rules derive nothing false from nothing
  by_cases hn : G.n = 0
  · exfalso
    have hS : PCTight.edgeEqs G.edges.toList = [] := by
      cases hl : G.edges.toList with
      | nil => rfl
      | cons g _ =>
        have := hvert g (by rw [hl]; exact List.mem_cons_self ..)
        omega
    rw [hS] at hD
    have := PCTight.Derives.sound hD (fun _ => 0) (fun q hq => by cases hq)
    exact absurd this (by decide)
  generalize hst1 : edgesPhase G cols idx degOf d (List.range G.edges.size)
    ⟨#[], #[], Array.replicate cols.size none, #[], false⟩ = st1
  generalize hst2 : queuePhase G cols idx degOf d G.n cols.size 0 st1 = st2
  cases hf : st2.found with
  | true => rfl
  | false =>
    exfalso
    have hg0 := good_init cols.size d degOf
    have hnf1 : st1.found = false := by
      cases h : st1.found with
      | false => rfl
      | true =>
        rw [← hst2, queuePhase_found G.n cols.size 0 st1 h] at hf
        rw [hf] at h
        cases h
    have hE := edgesPhase_spec (G := G) (cols := cols) (idx := idx) (degOf := degOf) (d := d)
      (List.range G.edges.size) _ hg0 rfl (by rw [hst1]; exact hnf1)
    rw [hst1] at hE
    obtain ⟨hg1, hgr1, hE1⟩ := hE
    have hQ := queuePhase_spec (G := G) (cols := cols) (idx := idx) (degOf := degOf) (d := d)
      G.n cols.size 0 st1 hg1 hnf1 (by rw [hst2]; exact hf)
    rw [hst2] at hQ
    obtain ⟨hg2, hgr2, hQ2⟩ := hQ
    have hlead : Leads (pivs st2) := leads_of_good hg2
    -- every edge line is in the final span
    have hEdge : ∀ e, e < G.edges.size → ∀ L, edgeLine G cols idx e = some L →
        InSpan cols.size (pivs st2) L := fun e he L hL =>
      span_mono (hgr2.pivs hg1) (hE1 e (List.mem_range.2 he) L hL)
    -- y_v times every pivot of degree below d is in the final span
    have hMul : ∀ k P, pivs st2 k = some P → ∀ (hk : k < cols.size), monoDeg cols[k] < d →
        ∀ v, v < G.n → ∀ L, mulLine cols idx v P = some L → InSpan cols.size (pivs st2) L := by
      intro k P hk hkC hdk v hv L hL
      obtain ⟨j, hj, hlj⟩ := pivs_some hk
      have hdj : (degOf[k]?).getD d < d := by rw [hdeg k hkC]; exact hdk
      have hjq := hg2.queued k j hj hdj
      obtain ⟨t, ht, hqt⟩ := List.getElem_of_mem hjq
      have ht' : t < st2.queue.size := by simpa using ht
      have hqt' : st2.queue[t] = j := by simpa using hqt
      have hle := queue_le hg2
      exact hQ2 t (Nat.zero_le t) (by omega) ht' P (by rw [hqt']; exact hlj) v hv L hL
    -- as combinations of the pivots
    have hmulRep : ∀ v, v < G.n → ∀ k P, pivs st2 k = some P → ∀ (hk : k < cols.size),
        monoDeg cols[k] < d →
        ∃ β : Nat → Fin 3, ∀ σ, σ v * lval cols σ P = cval cols σ (pivs st2) β := by
      intro v hv k P hk hkC hdk
      have hlow : ∀ t (h : t < cols.size), Cert.coef3 P.p P.q t % 3 ≠ 0 →
          monoDeg cols[t] ≤ monoDeg cols[k] := by
        intro t h hc
        have htk : t ≤ k := by
          apply Nat.le_of_not_lt
          intro hkt
          apply hc
          exact (cv_zero_iff t).1 ((hlead k P hk).2 t hkt)
        exact hcf.sorted t k htk hkC
      obtain ⟨M, hM⟩ := mulLine_exists hcf (by omega) hv hdk hlow
      obtain ⟨β, hβ, hβr⟩ := hMul k P hk hkC hdk v hv M hM
      exact ⟨β, fun σ => (mul_lval hM σ).symm.trans (span_val hβ hβr σ)⟩
    -- everything the rules derive is a combination of the pivots, and 1 is not
    have hpos : 0 < G.n := by omega
    have hrep := derives_spanRep (n := G.n) (d := d) (cols := cols) (piv := pivs st2)
      (lowVar G.n) (lowVar_lt hpos)
      (edges_spanRep hcf hd hloop hvert hEdge)
      (fun p hp hpd hpr v hv => spanRep_mul hcf.good hcf.complete hcf.sorted hlead
        (fun k P hk hkC hdk => hmulRep v hv k P hk hkC hdk) hp hpd hpr)
      hD
    exact spanRep_one_false hcf.good hlead hrep

/-! ## The certificate passes the checker -/

/-- The state at the end of `certifyT`. -/
def finalSt (G : Graph) (d : Nat) : St :=
  queuePhase G (columns G.n d) (indexOf (columns G.n d)) ((columns G.n d).map monoDeg) d G.n
    (columns G.n d).size 0
    (edgesPhase G (columns G.n d) (indexOf (columns G.n d)) ((columns G.n d).map monoDeg) d
      (List.range G.edges.size) ⟨#[], #[], Array.replicate (columns G.n d).size none, #[], false⟩)

theorem certifyT_eq (G : Graph) (d : Nat) :
    certifyT G d = if (finalSt G d).found then some (finalSt G d).steps.toList else none := rfl

theorem finalSt_rec (G : Graph) (d : Nat) :
    Rec G (columns G.n d) (indexOf (columns G.n d)) (finalSt G d) :=
  queuePhase_rec (G := G) (cols := columns G.n d) (idx := indexOf (columns G.n d))
    (degOf := (columns G.n d).map monoDeg) (d := d) G.n (columns G.n d).size 0 _
    (edgesPhase_rec (G := G) (cols := columns G.n d) (idx := indexOf (columns G.n d))
      (degOf := (columns G.n d).map monoDeg) (d := d) _ _ ⟨rfl, fun h => by cases h⟩)

/-- **Completeness of the program, given the column facts.** If the rules refute a loop-free
graph at degree d ≥ 2, the program answers "no coloring" at degree d. -/
theorem answerT_complete (G : Graph) (d : Nat) (hd : 2 ≤ d)
    (hloop : ∀ e ∈ G.edges.toList, e.1 ≠ e.2)
    (hvert : ∀ e ∈ G.edges.toList, e.1 < G.n ∧ e.2 < G.n)
    (hcf : ColFacts G.n d (columns G.n d) (indexOf (columns G.n d)))
    (hD : PCTight.Derives d (PCTight.edgeEqs G.edges.toList) (.const 1)) :
    answerT G d = true := by
  have hfound : (finalSt G d).found = true :=
    closure_found (degOf := (columns G.n d).map monoDeg) hd hcf
      (fun t h => by simp [h]) hloop hvert hD
  have hrec := finalSt_rec G d
  obtain ⟨L, hL, hp, hq, hr⟩ := hrec.found hfound
  unfold answerT
  rw [certifyT_eq, if_pos hfound]
  show check G d (finalSt G d).steps.toList = true
  unfold check
  simp only [hrec.run, hL, hp, hq]
  simp [hr]

end PCLink
