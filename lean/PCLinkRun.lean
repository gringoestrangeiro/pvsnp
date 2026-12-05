import PCLinkLoop

/-!
# Program link: the loop's steps and phases

What each part of `PCCertSize.certifyT` does to the state, read off the code:

* `insertStep_spec`: one step from a good state either finds 0 = r, or leaves a good state
  where the step's line is in the span of the pivots, with nothing lost.
* `insertStep_rec`: replaying the steps rebuilds the lines, and once 0 = r is found it is the
  last line. This is what `check` replays.
* `edgesPhase_spec`, `mulsPhase_spec`, `queuePhase_spec`: the same over each phase. After the
  queue phase, every queued line up to its fuel has been multiplied by every y_v.
* `queue_le`: a good state's queue holds at most C lines (each is the pivot of its own
  column), so the queue phase's fuel of C reaches every queued line.
-/

namespace PCLink

open PCCert PCCertSize
open Integrator (Graph Mono)

/-! ## Small facts -/

theorem lt_of_getElem?_some {α : Type} {xs : Array α} {k : Nat} {x : α} (h : xs[k]? = some x) :
    k < xs.size := by
  apply Nat.lt_of_not_le
  intro hle
  rw [Array.getElem?_eq_none hle] at h
  cases h

theorem or_zero {a b : Nat} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  have hb : ∀ i, (a ||| b).testBit i = false := by
    intro i; rw [h]; exact Nat.zero_testBit i
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    have := hb i
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
    rw [this.1, Nat.zero_testBit]
  · apply Nat.eq_of_testBit_eq
    intro i
    have := hb i
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
    rw [this.2, Nat.zero_testBit]

theorem push_old {α : Type} {xs : Array α} {x : α} {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]? = xs[i]? := by
  rw [Array.getElem?_push, if_neg (by omega)]

/-! ## The lines of edge and product steps are well formed -/

theorem edgeLine_some {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat} {e : Nat}
    {L : Line} (h : edgeLine G cols idx e = some L) :
    ∃ a b j1 j2 j3, G.edges[e]? = some (a, b) ∧
      findCol cols idx [(min a b, 2)] = some j1 ∧
      findCol cols idx [(min a b, 1), (max a b, 1)] = some j2 ∧
      findCol cols idx [(max a b, 2)] = some j3 ∧
      j1 < cols.size ∧ j2 < cols.size ∧ j3 < cols.size ∧
      L = ⟨(addF (addF (unitF j1) (unitF j2)) (unitF j3)).1,
        (addF (addF (unitF j1) (unitF j2)) (unitF j3)).2, 1⟩ := by
  unfold edgeLine at h
  simp only [Option.bind_eq_bind] at h
  match he : G.edges[e]? with
  | none => rw [he] at h; cases h
  | some (a, b) =>
    rw [he] at h
    simp only [Option.bind_some] at h
    match h1 : findCol cols idx [(min a b, 2)], h2 : findCol cols idx [(min a b, 1), (max a b, 1)],
        h3 : findCol cols idx [(max a b, 2)] with
    | some j1, some j2, some j3 =>
      rw [h1, h2, h3] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i hlt
        obtain ⟨hl1, hl2, hl3⟩ := hlt
        cases h
        exact ⟨a, b, j1, j2, j3, rfl, h1, h2, h3, hl1, hl2, hl3, rfl⟩
      · cases h
    | none, _, _ => rw [h1] at h; cases h
    | some _, none, _ => rw [h1, h2] at h; cases h
    | some _, some _, none => rw [h1, h2, h3] at h; cases h

theorem edgeLine_wf {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat} {e : Nat}
    {L : Line} (h : edgeLine G cols idx e = some L) :
    Dj (L.p, L.q) ∧ Low cols.size (L.p, L.q) := by
  obtain ⟨a, b, j1, j2, j3, -, -, -, -, hl1, hl2, hl3, rfl⟩ := edgeLine_some h
  exact ⟨dj_add (dj_add (dj_unit _) (dj_unit _)) (dj_unit _),
    low_add (low_add (low_unit hl1) (low_unit hl2)) (low_unit hl3)⟩

theorem mulForm_wf (cols : Array Mono) (idx : Std.HashMap Mono Nat) (v : Nat) (L : Line) :
    ∀ k f, mulForm cols idx v L k = some f → Dj f ∧ Low cols.size f := by
  intro k
  induction k with
  | zero =>
    intro f h
    simp only [mulForm] at h
    cases h
    exact ⟨dj_zero, low_zero _⟩
  | succ k ih =>
    intro f h
    simp only [mulForm, Option.bind_eq_bind] at h
    match hacc : mulForm cols idx v L k with
    | none => rw [hacc] at h; cases h
    | some acc =>
      rw [hacc] at h
      simp only [Option.bind_some] at h
      obtain ⟨dacc, lacc⟩ := ih acc hacc
      split at h
      · cases h
        exact ⟨dacc, lacc⟩
      · match hj : findCol cols idx (Integrator.monoMul [(v, 1)] ((cols[k]?).getD [])) with
        | none => rw [hj] at h; cases h
        | some j =>
          rw [hj] at h
          simp only [Option.bind_some] at h
          split at h
          · rename_i hlt
            cases h
            exact ⟨dj_add dacc (dj_scale (dj_unit j) _), low_add lacc (low_scale (low_unit hlt.1) _)⟩
          · cases h

theorem mulLine_wf {cols : Array Mono} {idx : Std.HashMap Mono Nat} {v : Nat} {L M : Line}
    (h : mulLine cols idx v L = some M) : Dj (M.p, M.q) ∧ Low cols.size (M.p, M.q) := by
  unfold mulLine at h
  simp only [Option.bind_eq_bind] at h
  match hf : mulForm cols idx v L cols.size with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    obtain ⟨df, lf⟩ := mulForm_wf cols idx v L cols.size f hf
    split at h
    · cases h
      exact ⟨df, lf⟩
    · match hj0 : findCol cols idx [(v, 1)] with
      | none => rw [hj0] at h; cases h
      | some j0 =>
        rw [hj0] at h
        simp only [Option.bind_some] at h
        split at h
        · rename_i hj
          cases h
          exact ⟨dj_add df (dj_scale (dj_unit j0) _), low_add lf (low_scale (low_unit hj) _)⟩
        · cases h

theorem stepLine_mul {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {lines : Array Line} {v i : Nat} {P : Line} (hP : lines[i]? = some P) :
    stepLine G cols idx lines (Step.mul v i) = mulLine cols idx v P := by
  simp only [stepLine, Option.bind_eq_bind, hP, Option.bind_some]

theorem stepLine_mul_wf {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {lines : Array Line} {v i : Nat} {L : Line}
    (h : stepLine G cols idx lines (Step.mul v i) = some L) :
    Dj (L.p, L.q) ∧ Low cols.size (L.p, L.q) := by
  match hi : lines[i]? with
  | none =>
    simp only [stepLine, Option.bind_eq_bind, hi, Option.bind_none] at h
    cases h
  | some P =>
    rw [stepLine_mul hi] at h
    exact mulLine_wf h

/-! ## One step: `insertStep` -/

theorem insertStep_found {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {degOf : Array Nat} {d : Nat} {st : St} (h : st.found = true) (s : Step) :
    insertStep G cols idx degOf d st s = st := by
  unfold insertStep
  simp [h]

/-- **`insertStep`.** From a good state that has not found 0 = r, a step whose line L is well
formed either finds 0 = r, or leaves a good state with L in the span of the pivots and nothing
lost. A step without a line changes nothing. -/
theorem insertStep_spec {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {degOf : Array Nat} {d : Nat} {st : St} (hg : Good cols.size d degOf st)
    (hnf : st.found = false) (s : Step)
    (hwf : ∀ L, stepLine G cols idx st.lines s = some L →
      Dj (L.p, L.q) ∧ Low cols.size (L.p, L.q)) :
    (insertStep G cols idx degOf d st s).found = true ∨
    ((insertStep G cols idx degOf d st s).found = false ∧
      Good cols.size d degOf (insertStep G cols idx degOf d st s) ∧
      (∀ L, stepLine G cols idx st.lines s = some L →
        InSpan cols.size (pivs (insertStep G cols idx degOf d st s)) L) ∧
      Grows st (insertStep G cols idx degOf d st s)) := by
  unfold insertStep
  simp only [hnf, Bool.false_eq_true, if_false]
  split
  · rename_i hs
    right
    exact ⟨hnf, hg, (fun L h => by rw [hs] at h; cases h), Grows.refl st⟩
  · rename_i L hs
    obtain ⟨hLd, hLl⟩ := hwf L hs
    have hP1 : PivOK cols.size (st.lines.push L) st.pivotOf := pivOK_push hg.piv L
    obtain ⟨ts, hts, hpiv, hd', hl', hend⟩ := reduce_spec hP1 cols.size L [] hLd hLl
      (fun hz => (lead_spec hLd hLl hz).1)
    simp only [List.nil_append] at hts
    rw [hts]
    have hsz1 : (st.lines.push L).size = st.lines.size + 1 := Array.size_push ..
    have hpre1 : ∀ i, i < st.lines.size → (st.lines.push L)[i]? = st.lines[i]? :=
      fun i hi => push_old hi
    have hL1 : (st.lines.push L)[st.lines.size]'(by omega) = L := Array.getElem_push_eq
    -- every term points at an old pivot line, which is in any span containing the old pivots
    have hterm : ∀ t ∈ ts, ∃ k : Nat, k < cols.size ∧ st.pivotOf[k]? = some (some t.2) ∧
        t.2 < st.lines.size := by
      intro t ht
      obtain ⟨k, hk⟩ := hpiv t ht
      refine ⟨k, ?_, hk, hg.piv_lt hk⟩
      rw [← hg.piv.size]
      exact lt_of_getElem?_some hk
    have hterms_span : ∀ Q : Piv, (∀ k P, pivs st k = some P → Q k = some P) →
        ∀ t ∈ ts, Dj ((((st.lines.push L)[t.2]?).getD default).p,
          (((st.lines.push L)[t.2]?).getD default).q) ∧
          InSpan cols.size Q (((st.lines.push L)[t.2]?).getD default) := by
      intro Q hQ t ht
      obtain ⟨k, hkC, hk, hlt⟩ := hterm t ht
      have e1 : ((st.lines.push L)[t.2]?).getD default = st.lines[t.2] := by
        rw [hpre1 _ hlt]
        simp [hlt]
      rw [e1]
      refine ⟨hg.dj _ hlt, span_pivot hkC (hQ k _ ?_)⟩
      rw [pivs_eq hk]
      simp [hlt]
    by_cases hemp : ts = []
    · -- nothing to reduce: L itself is the final line
      subst hemp
      have hw : withComb G cols idx (st.lines.push L) (st.steps.push s)
          ((st.lines.push L).size - 1) [] =
          (st.lines.push L, st.steps.push s, (st.lines.push L).size - 1) := by
        simp [withComb]
      rw [hw]
      dsimp only
      have hfin : (st.lines.push L).size - 1 = st.lines.size := by omega
      have key := settle_spec (degOf := degOf) (d := d) hg hnf (lines := st.lines.push L)
        (steps := st.steps.push s) (fin := (st.lines.push L).size - 1) (L := L) hpre1 (by omega)
        (by
          intro i h hi
          have : i = st.lines.size := by omega
          subst this
          rw [hL1]
          exact ⟨hLd, hLl⟩)
        (by omega) (by omega)
        (by
          simp only [hfin, hL1]
          simpa [applyT] using hend)
        (by
          intro Q _ hQ
          simp only [hfin, hL1] at hQ
          exact hQ)
      rcases key with h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, h2, fun L' hL' => ?_, h4⟩
        rw [hs] at hL'
        cases hL'
        exact h3
    · -- one `comb` step: the reduced line M
      have hlt1 : ∀ t ∈ ts, t.2 < (st.lines.push L).size := by
        intro t ht
        obtain ⟨_, _, _, hlt⟩ := hterm t ht
        omega
      have hM := combAux_eq (st.lines.push L) ts (L.p, L.q) L.r hlt1
      have hcomb : stepLine G cols idx (st.lines.push L)
          (Step.comb ((st.lines.push L).size - 1) ts) =
          some ⟨(applyT (st.lines.push L) ts (L.p, L.q)).1,
            (applyT (st.lines.push L) ts (L.p, L.q)).2,
            applyR (st.lines.push L) ts L.r % 3⟩ := by
        simp only [stepLine, combLine, Option.bind_eq_bind]
        rw [show (st.lines.push L).size - 1 = st.lines.size by omega, Array.getElem?_push_size,
          Option.bind_some]
        exact hM
      have hne : ts.isEmpty = false := by
        cases ts with
        | nil => exact absurd rfl hemp
        | cons _ _ => rfl
      have hw : withComb G cols idx (st.lines.push L) (st.steps.push s)
          ((st.lines.push L).size - 1) ts =
          ((st.lines.push L).push ⟨(applyT (st.lines.push L) ts (L.p, L.q)).1,
            (applyT (st.lines.push L) ts (L.p, L.q)).2,
            applyR (st.lines.push L) ts L.r % 3⟩,
           (st.steps.push s).push (Step.comb ((st.lines.push L).size - 1) ts),
           (st.lines.push L).size) := by
        unfold withComb
        simp only [hne, Bool.false_eq_true, if_false, hcomb]
      rw [hw]
      dsimp only
      have hM1 : ((st.lines.push L).push ⟨(applyT (st.lines.push L) ts (L.p, L.q)).1,
            (applyT (st.lines.push L) ts (L.p, L.q)).2,
            applyR (st.lines.push L) ts L.r % 3⟩)[(st.lines.push L).size]'(by simp) =
          ⟨(applyT (st.lines.push L) ts (L.p, L.q)).1,
            (applyT (st.lines.push L) ts (L.p, L.q)).2,
            applyR (st.lines.push L) ts L.r % 3⟩ := Array.getElem_push_eq
      have key := settle_spec (degOf := degOf) (d := d) hg hnf
        (lines := (st.lines.push L).push ⟨(applyT (st.lines.push L) ts (L.p, L.q)).1,
            (applyT (st.lines.push L) ts (L.p, L.q)).2,
            applyR (st.lines.push L) ts L.r % 3⟩)
        (steps := (st.steps.push s).push (Step.comb ((st.lines.push L).size - 1) ts))
        (fin := (st.lines.push L).size) (L := L)
        (fun i hi => by rw [push_old (by omega)]; exact hpre1 i hi)
        (by simp only [Array.size_push]; omega)
        (by
          intro i h hi
          by_cases hi2 : i = st.lines.size
          · subst hi2
            rw [Array.getElem_push_lt (by omega), hL1]
            exact ⟨hLd, hLl⟩
          · have : i = (st.lines.push L).size := by simp at h ⊢; omega
            subst this
            rw [hM1]
            exact ⟨hd', hl'⟩)
        (by simp) (by omega)
        (by
          rw [hM1]
          exact hend)
        (by
          intro Q hQ hspan
          rw [hM1] at hspan
          have h1 : InSpan cols.size Q ⟨(applyT (st.lines.push L) ts (L.p, L.q)).1,
              (applyT (st.lines.push L) ts (L.p, L.q)).2, applyR (st.lines.push L) ts L.r⟩ :=
            span_congr hspan (fun _ _ => rfl) (f3_mod _)
          exact span_unapply (st.lines.push L) ts (L.p, L.q) L.r hLd (hterms_span Q hQ) h1)
      rcases key with h | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, h2, fun L' hL' => ?_, h4⟩
        rw [hs] at hL'
        cases hL'
        exact h3

/-! ## Replay: what `check` sees -/

/-- Replaying the steps rebuilds the lines; once 0 = r is found, it is the last line. -/
structure Rec (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) (st : St) : Prop where
  run : run G cols idx st.steps.toList #[] = some st.lines
  found : st.found = true → ∃ L, st.lines[st.lines.size - 1]? = some L ∧
    L.p = 0 ∧ L.q = 0 ∧ L.r % 3 ≠ 0

theorem run_append (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) :
    ∀ (l : List Step) (s : Step) (lines ls : Array Line) (L : Line),
      run G cols idx l lines = some ls → stepLine G cols idx ls s = some L →
      run G cols idx (l ++ [s]) lines = some (ls.push L) := by
  intro l
  induction l with
  | nil =>
    intro s lines ls L h hs
    simp only [run] at h
    cases h
    simp [run, hs]
  | cons s0 rest ih =>
    intro s lines ls L h hs
    simp only [List.cons_append, run, Option.bind_eq_bind] at h ⊢
    match h0 : stepLine G cols idx lines s0 with
    | none => rw [h0] at h; cases h
    | some L0 =>
      rw [h0] at h
      simp only [Option.bind_some] at h ⊢
      exact ih s (lines.push L0) ls L h hs

theorem withComb_cases (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat)
    (lines : Array Line) (steps : Array Step) (i : Nat) (terms : List (Nat × Nat)) :
    withComb G cols idx lines steps i terms = (lines, steps, i) ∨
    ∃ M, stepLine G cols idx lines (Step.comb i terms) = some M ∧
      withComb G cols idx lines steps i terms =
        (lines.push M, steps.push (Step.comb i terms), lines.size) := by
  unfold withComb
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · rename_i M hM
      exact Or.inr ⟨M, hM, rfl⟩

theorem settle_rec {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {degOf : Array Nat} {d : Nat} {st : St} (hnf : st.found = false)
    {lines : Array Line} {steps : Array Step} {fin : Nat}
    (hrun : run G cols idx steps.toList #[] = some lines) (hfin : fin = lines.size - 1) :
    Rec G cols idx (settle degOf d st lines steps fin) := by
  unfold settle
  dsimp only
  split
  · rename_i hz
    refine ⟨hrun, fun hf => ?_⟩
    have hf' : ((lines[fin]?).getD default).r % 3 ≠ 0 := by
      intro h0
      simp [h0] at hf
    rw [← hfin]
    cases hM : lines[fin]? with
    | none =>
      rw [hM] at hf'
      exact absurd rfl hf'
    | some X =>
      rw [hM] at hz hf'
      exact ⟨X, rfl, (or_zero hz).1, (or_zero hz).2, hf'⟩
  · split
    · exact ⟨hrun, fun hf => by simp [hnf] at hf⟩
    · exact ⟨hrun, fun hf => by simp [hnf] at hf⟩

theorem insertStep_rec {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat}
    {degOf : Array Nat} {d : Nat} {st : St} (hr : Rec G cols idx st) (s : Step) :
    Rec G cols idx (insertStep G cols idx degOf d st s) := by
  unfold insertStep
  split
  · exact hr
  · rename_i hnf
    have hnf' : st.found = false := by simpa using hnf
    split
    · exact hr
    · rename_i L hs
      have hrun1 : run G cols idx (st.steps.push s).toList #[] = some (st.lines.push L) := by
        rw [Array.toList_push]
        exact run_append G cols idx _ s _ _ L hr.run hs
      rcases withComb_cases G cols idx (st.lines.push L) (st.steps.push s)
          ((st.lines.push L).size - 1) (reduce (st.lines.push L) st.pivotOf cols.size L [])
          with hw | ⟨M, hM, hw⟩
      · simp only [hw]
        exact settle_rec hnf' hrun1 rfl
      · simp only [hw]
        refine settle_rec hnf' ?_ (by simp)
        rw [Array.toList_push]
        exact run_append G cols idx _ _ _ _ M hrun1 hM

/-! ## The phases -/

section Phases

variable {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat} {degOf : Array Nat}
  {d : Nat}

theorem edgesPhase_found : ∀ (es : List Nat) (st : St), st.found = true →
    edgesPhase G cols idx degOf d es st = st
  | [], _, _ => rfl
  | e :: rest, st, h => by
    simp only [edgesPhase, insertStep_found h]
    exact edgesPhase_found rest st h

theorem mulsPhase_found (i : Nat) : ∀ (vs : List Nat) (st : St), st.found = true →
    mulsPhase G cols idx degOf d i vs st = st
  | [], _, _ => rfl
  | v :: rest, st, h => by
    simp only [mulsPhase, insertStep_found h]
    exact mulsPhase_found i rest st h

theorem queuePhase_found (n : Nat) : ∀ (fuel qi : Nat) (st : St), st.found = true →
    queuePhase G cols idx degOf d n fuel qi st = st
  | 0, _, _, _ => rfl
  | fuel + 1, qi, st, h => by
    simp only [queuePhase]
    split
    · rename_i i _
      rw [mulsPhase_found i _ st h]
      exact queuePhase_found n fuel (qi + 1) st h
    · rfl

theorem edgesPhase_rec : ∀ (es : List Nat) (st : St), Rec G cols idx st →
    Rec G cols idx (edgesPhase G cols idx degOf d es st)
  | [], _, h => h
  | e :: rest, st, h => by
    simp only [edgesPhase]
    exact edgesPhase_rec rest _ (insertStep_rec h _)

theorem mulsPhase_rec (i : Nat) : ∀ (vs : List Nat) (st : St), Rec G cols idx st →
    Rec G cols idx (mulsPhase G cols idx degOf d i vs st)
  | [], _, h => h
  | v :: rest, st, h => by
    simp only [mulsPhase]
    exact mulsPhase_rec i rest _ (insertStep_rec h _)

theorem queuePhase_rec (n : Nat) : ∀ (fuel qi : Nat) (st : St), Rec G cols idx st →
    Rec G cols idx (queuePhase G cols idx degOf d n fuel qi st)
  | 0, _, _, h => h
  | fuel + 1, qi, st, h => by
    simp only [queuePhase]
    split
    · rename_i i _
      exact queuePhase_rec n fuel (qi + 1) _ (mulsPhase_rec i _ _ h)
    · exact h

/-- **Edge phase.** If the loop has not found 0 = r by the end, every edge's line is in the span. -/
theorem edgesPhase_spec : ∀ (es : List Nat) (st : St), Good cols.size d degOf st →
    st.found = false → (edgesPhase G cols idx degOf d es st).found = false →
    Good cols.size d degOf (edgesPhase G cols idx degOf d es st) ∧
    Grows st (edgesPhase G cols idx degOf d es st) ∧
    ∀ e ∈ es, ∀ L, edgeLine G cols idx e = some L →
      InSpan cols.size (pivs (edgesPhase G cols idx degOf d es st)) L
  | [], st, hg, _, _ => ⟨hg, Grows.refl st, fun e he => by cases he⟩
  | e :: rest, st, hg, hnf, hfin => by
    simp only [edgesPhase] at hfin ⊢
    rcases insertStep_spec (G := G) (idx := idx) hg hnf (Step.edge e)
        (fun L h => edgeLine_wf h) with h1 | ⟨hnf1, hg1, hsp1, hgr1⟩
    · rw [edgesPhase_found rest _ h1] at hfin
      rw [hfin] at h1
      cases h1
    · obtain ⟨hg2, hgr2, hsp2⟩ := edgesPhase_spec rest _ hg1 hnf1 hfin
      refine ⟨hg2, hgr1.trans hgr2, fun e' he' L hL => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact span_mono (hgr2.pivs hg1) (hsp1 L hL)
      · exact hsp2 e' he' L hL

/-- **Products of one line.** If the loop has not found 0 = r by the end, y_v times line i is
in the span for every v of the list. -/
theorem mulsPhase_spec (i : Nat) : ∀ (vs : List Nat) (st : St), Good cols.size d degOf st →
    st.found = false → (mulsPhase G cols idx degOf d i vs st).found = false →
    Good cols.size d degOf (mulsPhase G cols idx degOf d i vs st) ∧
    Grows st (mulsPhase G cols idx degOf d i vs st) ∧
    ∀ P, st.lines[i]? = some P → ∀ v ∈ vs, ∀ L, mulLine cols idx v P = some L →
      InSpan cols.size (pivs (mulsPhase G cols idx degOf d i vs st)) L
  | [], st, hg, _, _ => ⟨hg, Grows.refl st, fun _ _ v hv => by cases hv⟩
  | v :: rest, st, hg, hnf, hfin => by
    simp only [mulsPhase] at hfin ⊢
    rcases insertStep_spec (G := G) (idx := idx) hg hnf (Step.mul v i)
        (fun L h => stepLine_mul_wf h) with h1 | ⟨hnf1, hg1, hsp1, hgr1⟩
    · rw [mulsPhase_found i rest _ h1] at hfin
      rw [hfin] at h1
      cases h1
    · obtain ⟨hg2, hgr2, hsp2⟩ := mulsPhase_spec i rest _ hg1 hnf1 hfin
      refine ⟨hg2, hgr1.trans hgr2, fun P hP v' hv' L hL => ?_⟩
      rcases List.mem_cons.1 hv' with rfl | hv'
      · exact span_mono (hgr2.pivs hg1) (hsp1 L (by rw [stepLine_mul hP]; exact hL))
      · have hP1 : (insertStep G cols idx degOf d st (Step.mul v i)).lines[i]? = some P := by
          rw [hgr1.lines i (lt_of_getElem?_some hP)]
          exact hP
        exact hsp2 P hP1 v' hv' L hL

/-- Queue entries are lines of the state. -/
theorem Good.queue_lt {C : Nat} {st : St} (hg : Good C d degOf st) {t : Nat}
    (ht : t < st.queue.size) : st.queue[t] < st.lines.size := by
  obtain ⟨k, hk, -⟩ := hg.qpiv t ht
  exact hg.piv_lt hk

/-- **Queue phase.** If the loop has not found 0 = r by the end, every queue entry from qi up
to the fuel has been multiplied by every y_v (v < n), and those products are in the span. -/
theorem queuePhase_spec (n : Nat) : ∀ (fuel qi : Nat) (st : St), Good cols.size d degOf st →
    st.found = false → (queuePhase G cols idx degOf d n fuel qi st).found = false →
    Good cols.size d degOf (queuePhase G cols idx degOf d n fuel qi st) ∧
    Grows st (queuePhase G cols idx degOf d n fuel qi st) ∧
    ∀ t, qi ≤ t → t < qi + fuel →
      ∀ (ht : t < (queuePhase G cols idx degOf d n fuel qi st).queue.size) (P : Line),
      (queuePhase G cols idx degOf d n fuel qi st).lines[
        (queuePhase G cols idx degOf d n fuel qi st).queue[t]]? = some P →
      ∀ v, v < n → ∀ L, mulLine cols idx v P = some L →
        InSpan cols.size (pivs (queuePhase G cols idx degOf d n fuel qi st)) L
  | 0, qi, st, hg, _, _ => ⟨hg, Grows.refl st, fun t h1 h2 => by omega⟩
  | fuel + 1, qi, st, hg, hnf, hfin => by
    cases hi : st.queue[qi]? with
    | none =>
      have he : queuePhase G cols idx degOf d n (fuel + 1) qi st = st := by
        simp only [queuePhase, hi]
      rw [he]
      refine ⟨hg, Grows.refl st, fun t h1 h2 ht => ?_⟩
      exfalso
      have : st.queue.size ≤ qi := by
        apply Nat.le_of_not_lt
        intro hlt
        rw [Array.getElem?_eq_getElem hlt] at hi
        cases hi
      omega
    | some i =>
      have he : queuePhase G cols idx degOf d n (fuel + 1) qi st =
          queuePhase G cols idx degOf d n fuel (qi + 1)
            (mulsPhase G cols idx degOf d i (List.range n) st) := by
        simp only [queuePhase, hi]
      rw [he] at hfin ⊢
      -- the products of line i, then the rest of the queue
      have hnf1 : (mulsPhase G cols idx degOf d i (List.range n) st).found = false := by
        cases h : (mulsPhase G cols idx degOf d i (List.range n) st).found with
        | false => rfl
        | true =>
          rw [queuePhase_found n fuel (qi + 1) _ h] at hfin
          rw [hfin] at h
          cases h
      obtain ⟨hg1, hgr1, hsp1⟩ := mulsPhase_spec i (List.range n) st hg hnf hnf1
      obtain ⟨hg2, hgr2, hsp2⟩ := queuePhase_spec n fuel (qi + 1) _ hg1 hnf1 hfin
      refine ⟨hg2, hgr1.trans hgr2, fun t h1 h2 ht P hP v hv L hL => ?_⟩
      by_cases htq : t = qi
      · subst htq
        have hq : t < st.queue.size := lt_of_getElem?_some hi
        have hqi : st.queue[t] = i := by
          rw [Array.getElem?_eq_getElem hq] at hi
          exact Option.some.inj hi
        have hq2 := (hgr1.trans hgr2).queue t hq
        rw [Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem hq] at hq2
        have hq3 := Option.some.inj hq2
        rw [hq3, hqi] at hP
        have hilt : i < st.lines.size := by
          rw [← hqi]
          exact hg.queue_lt hq
        rw [(hgr1.trans hgr2).lines i hilt] at hP
        exact span_mono (hgr2.pivs hg1) (hsp1 P hP v (List.mem_range.2 hv) L hL)
      · exact hsp2 t (by omega) (by omega) ht P hP v hv L hL

end Phases

/-! ## The queue holds at most one line per column -/

/-- Pigeonhole: an injective map from [0, m) into [0, C) has m ≤ C. -/
theorem inj_le : ∀ (m C : Nat) (f : Nat → Nat), (∀ i, i < m → f i < C) →
    (∀ i j, i < m → j < m → f i = f j → i = j) → m ≤ C := by
  intro m
  induction m with
  | zero => intros; exact Nat.zero_le _
  | succ m ih =>
    intro C f hlt hinj
    have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt m (Nat.lt_succ_self m))
    -- send the value C - 1 to f m
    let g : Nat → Nat := fun i => if f i = C - 1 then f m else f i
    have hg : ∀ i, i < m → g i < C - 1 := by
      intro i hi
      simp only [g]
      split
      · rename_i h
        have hne : f m ≠ C - 1 := by
          intro h'
          have := hinj i m (by omega) (by omega) (h.trans h'.symm)
          omega
        have := hlt m (by omega)
        omega
      · rename_i h
        have := hlt i (by omega)
        omega
    have hginj : ∀ i j, i < m → j < m → g i = g j → i = j := by
      intro i j hi hj hij
      simp only [g] at hij
      split at hij <;> split at hij
      · rename_i h1 h2
        exact hinj i j (by omega) (by omega) (h1.trans h2.symm)
      · have := hinj m j (by omega) (by omega) hij
        omega
      · have := hinj i m (by omega) (by omega) hij
        omega
      · exact hinj i j (by omega) (by omega) hij
    have := ih (C - 1) g hg hginj
    omega

/-- A good state's queue holds at most C lines: each is the pivot of its own column. -/
theorem queue_le {C d : Nat} {degOf : Array Nat} {st : St} (hg : Good C d degOf st) :
    st.queue.size ≤ C := by
  let f : Nat → Nat := fun t =>
    if h : t < st.queue.size then Classical.choose (hg.qpiv t h) else 0
  have hf : ∀ t (h : t < st.queue.size), st.pivotOf[f t]? = some (some st.queue[t]) := by
    intro t h
    simp only [f, dif_pos h]
    exact (Classical.choose_spec (hg.qpiv t h)).1
  apply inj_le st.queue.size C f
  · intro t ht
    rw [← hg.piv.size]
    exact lt_of_getElem?_some (hf t ht)
  · intro i j hi hj hij
    have h1 := hf i hi
    have h2 := hf j hj
    rw [hij, h2] at h1
    have hq : st.queue[j] = st.queue[i] := Option.some.inj (Option.some.inj h1)
    have hnd := hg.qnodup
    have := (List.getElem_inj (xs := st.queue.toList) (h₀ := by simpa using hi)
      (h₁ := by simpa using hj) hnd).1 (by simpa using hq.symm)
    exact this

end PCLink
