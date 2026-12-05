import PCLinkVec
import PCCertSize

/-!
# Program link: the closed loop's state

What the loop (`PCCertSize.certifyT`) keeps true as it runs, and what it has built when it
stops. Part 1: `reduce`, the step that cancels a new line against the pivots, leading column
first.

* `applyT`: a list of `comb` terms (c, j) applied to a form: f + Σ c·Pⱼ.
* `combAux_eq`: the checker's `combAux` computes exactly that (when every j is a line).
* `reduce_spec`: with every pivot leading at its own column, `reduce` returns terms that all
  point at pivots, and applying them leaves either the zero line or a line whose leading
  column has no pivot yet. Its fuel of C steps is enough: each step clears the current leading
  column and leaves only lower ones.
-/

namespace PCLink

open PCCert PCCertSize

/-! ## Applying comb terms -/

/-- f + Σ c·Pⱼ over the terms, forms only. -/
def applyT (lines : Array Line) : List (Nat × Nat) → Form → Form
  | [], f => f
  | (c, j) :: ts, f =>
    let P := (lines[j]?).getD default
    applyT lines ts (addF f (scaleF c (P.p, P.q)))

/-- r + Σ c·(Pⱼ's right side) over the terms. -/
def applyR (lines : Array Line) : List (Nat × Nat) → Nat → Nat
  | [], r => r
  | (c, j) :: ts, r => applyR lines ts (r + c * ((lines[j]?).getD default).r)

theorem combAux_eq (lines : Array Line) :
    ∀ (ts : List (Nat × Nat)) (f : Form) (r : Nat), (∀ t ∈ ts, t.2 < lines.size) →
      combAux lines ts f r = some ⟨(applyT lines ts f).1, (applyT lines ts f).2,
        applyR lines ts r % 3⟩ := by
  intro ts
  induction ts with
  | nil => intro f r _; rfl
  | cons t ts ih =>
    intro f r hts
    obtain ⟨c, j⟩ := t
    have hj : j < lines.size := hts (c, j) (by simp)
    have hj' : lines[j]? = some lines[j] := by simp [hj]
    simp only [combAux, applyT, applyR]
    rw [hj']
    exact ih _ _ (fun t ht => hts t (List.mem_cons_of_mem _ ht))

/-! ## Pivots of a pivot table -/

/-- The pivot slots of the loop point at lines that lead at their own column. -/
structure PivOK (C : Nat) (lines : Array Line) (pivotOf : Array (Option Nat)) : Prop where
  size : pivotOf.size = C
  idx : ∀ (k j : Nat), pivotOf[k]? = some (some j) → j < lines.size
  dj : ∀ (k j : Nat), pivotOf[k]? = some (some j) →
    Dj ((lines[j]?.getD default).p, (lines[j]?.getD default).q)
  low : ∀ (k j : Nat), pivotOf[k]? = some (some j) →
    Low C ((lines[j]?.getD default).p, (lines[j]?.getD default).q)
  lead : ∀ (k j : Nat), pivotOf[k]? = some (some j) →
    cv ((lines[j]?.getD default).p, (lines[j]?.getD default).q) k ≠ 0 ∧
    ∀ t, k < t → cv ((lines[j]?.getD default).p, (lines[j]?.getD default).q) t = 0

/-- The reduction coefficient clears the leading column: x + c·y = 0 when y ≠ 0 and
c = (3 − (x·y) mod 3) mod 3. -/
theorem clear_lead (x y : Fin 3) (hy : y ≠ 0) :
    x + f3 ((3 - (x.val * y.val) % 3) % 3) * y = 0 := by
  revert x y
  decide

theorem f3_coef3 (f : Form) (k : Nat) : f3 (Cert.coef3 f.1 f.2 k % 3) = cv f k := by
  simp only [cv, f3_mod]

theorem fin3_val_eq (f : Form) (k : Nat) : (cv f k).val = Cert.coef3 f.1 f.2 k % 3 := rfl

/-- Below `ℓ` (every column from ℓ up is 0) means the leading column is below ℓ. -/
theorem lead_lt {C : Nat} {f : Form} (hd : Dj f) (hl : Low C f) (h : f.1 ||| f.2 ≠ 0) (ℓ : Nat)
    (hz : ∀ t, ℓ ≤ t → cv f t = 0) : Nat.log2 (f.1 ||| f.2) < ℓ := by
  obtain ⟨_, hne, _⟩ := lead_spec hd hl h
  apply Nat.lt_of_not_le
  intro hle
  exact hne ((cv_zero_iff _).1 (hz _ hle))

/-- **`reduce`.** With every pivot leading at its own column and enough fuel (more than the
current leading column), `reduce` returns the terms it was given followed by terms that each
point at a pivot; applying those to `cur` leaves the zero line or a line whose leading column
has an empty pivot slot. -/
theorem reduce_spec {C : Nat} {lines : Array Line} {pivotOf : Array (Option Nat)}
    (hP : PivOK C lines pivotOf) :
    ∀ (fuel : Nat) (cur : Line) (terms : List (Nat × Nat)),
      Dj (cur.p, cur.q) → Low C (cur.p, cur.q) →
      (cur.p ||| cur.q ≠ 0 → Nat.log2 (cur.p ||| cur.q) < fuel) →
      ∃ ts, reduce lines pivotOf fuel cur terms = terms ++ ts ∧
        (∀ t ∈ ts, ∃ k : Nat, pivotOf[k]? = some (some t.2)) ∧
        Dj (applyT lines ts (cur.p, cur.q)) ∧ Low C (applyT lines ts (cur.p, cur.q)) ∧
        ((applyT lines ts (cur.p, cur.q)).1 ||| (applyT lines ts (cur.p, cur.q)).2 = 0 ∨
          pivotOf[Nat.log2 ((applyT lines ts (cur.p, cur.q)).1 |||
            (applyT lines ts (cur.p, cur.q)).2)]? = some none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur terms hd hl hfuel
    have hz : cur.p ||| cur.q = 0 := by
      apply Classical.byContradiction
      intro h
      exact absurd (hfuel h) (Nat.not_lt_zero _)
    exact ⟨[], by simp [reduce], by simp, hd, hl, Or.inl hz⟩
  | succ fuel ih =>
    intro cur terms hd hl hfuel
    by_cases hz : cur.p ||| cur.q = 0
    · refine ⟨[], ?_, by simp, hd, hl, Or.inl hz⟩
      simp [reduce, hz]
    · obtain ⟨hℓC, hℓne, hℓabove⟩ := lead_spec hd hl hz
      dsimp only at hℓC hℓne hℓabove
      have hslot : ∃ x, pivotOf[Nat.log2 (cur.p ||| cur.q)]? = some x := by
        refine ⟨pivotOf[Nat.log2 (cur.p ||| cur.q)]'(by rw [hP.size]; exact hℓC), ?_⟩
        simp [hP.size, hℓC]
      obtain ⟨x, hx⟩ := hslot
      cases x with
      | none =>
        refine ⟨[], ?_, by simp, hd, hl, Or.inr hx⟩
        simp [reduce, hz, hx]
      | some j =>
        -- one reduction step, then the induction hypothesis
        have hPd : Dj (((lines[j]?).getD default).p, ((lines[j]?).getD default).q) := hP.dj _ _ hx
        have hPl : Low C (((lines[j]?).getD default).p, ((lines[j]?).getD default).q) :=
          hP.low _ _ hx
        have hPlead := hP.lead _ _ hx
        obtain ⟨c, hc⟩ : ∃ c, c = (3 - (Cert.coef3 cur.p cur.q (Nat.log2 (cur.p ||| cur.q)) % 3 *
            (Cert.coef3 ((lines[j]?).getD default).p ((lines[j]?).getD default).q
              (Nat.log2 (cur.p ||| cur.q)) % 3)) % 3) % 3 := ⟨_, rfl⟩
        have hfd : Dj (addF (cur.p, cur.q)
            (scaleF c (((lines[j]?).getD default).p, ((lines[j]?).getD default).q))) :=
          dj_add hd (dj_scale hPd c)
        have hfl : Low C (addF (cur.p, cur.q)
            (scaleF c (((lines[j]?).getD default).p, ((lines[j]?).getD default).q))) :=
          low_add hl (low_scale hPl c)
        -- the new line is 0 from the leading column up
        have hfz : ∀ t, Nat.log2 (cur.p ||| cur.q) ≤ t → cv (addF (cur.p, cur.q)
            (scaleF c (((lines[j]?).getD default).p, ((lines[j]?).getD default).q))) t = 0 := by
          intro t ht
          rw [cv_add hd (dj_scale hPd c), cv_scale hPd]
          by_cases hte : t = Nat.log2 (cur.p ||| cur.q)
          · rw [hte, hc]
            have key := clear_lead (cv (cur.p, cur.q) (Nat.log2 (cur.p ||| cur.q)))
              (cv (((lines[j]?).getD default).p, ((lines[j]?).getD default).q)
                (Nat.log2 (cur.p ||| cur.q))) hPlead.1
            rw [fin3_val_eq, fin3_val_eq] at key
            exact key
          · have h1 : cv (cur.p, cur.q) t = 0 := (cv_zero_iff t).2 (hℓabove t (by omega))
            rw [h1, hPlead.2 t (by omega)]
            simp
        have hfuel' : ∀ f : Form, f = addF (cur.p, cur.q)
            (scaleF c (((lines[j]?).getD default).p, ((lines[j]?).getD default).q)) →
            f.1 ||| f.2 ≠ 0 → Nat.log2 (f.1 ||| f.2) < fuel := by
          intro f hf hf0
          subst hf
          have h1 := lead_lt hfd hfl hf0 _ hfz
          have h2 := hfuel hz
          omega
        obtain ⟨ts, hts, hpiv, hd', hl', hend⟩ :=
          ih ⟨(addF (cur.p, cur.q)
            (scaleF c (((lines[j]?).getD default).p, ((lines[j]?).getD default).q))).1,
            (addF (cur.p, cur.q)
            (scaleF c (((lines[j]?).getD default).p, ((lines[j]?).getD default).q))).2,
            (cur.r + c * ((lines[j]?).getD default).r) % 3⟩ (terms ++ [(c, j)])
            hfd hfl (hfuel' _ rfl)
        refine ⟨(c, j) :: ts, ?_, ?_, hd', hl', hend⟩
        · simp only [reduce, hz, if_false]
          rw [hx]
          simp only [List.append_assoc, List.singleton_append] at hts
          subst hc
          exact hts
        · intro t ht
          rcases List.mem_cons.1 ht with rfl | ht
          · exact ⟨_, hx⟩
          · exact hpiv t ht

/-! ## The span only depends on coefficients; undoing a reduction -/

theorem span_congr {C : Nat} {Q : Piv} {L L' : Line} (h : InSpan C Q L)
    (hc : ∀ t < C, cv (L.p, L.q) t = cv (L'.p, L'.q) t) (hr : f3 L.r = f3 L'.r) :
    InSpan C Q L' := by
  obtain ⟨a, ha, hra⟩ := h
  exact ⟨a, fun t ht => (hc t ht).symm.trans (ha t ht), hr.symm.trans hra⟩

theorem f3_c_dbl (c : Nat) : f3 c + f3 (2 * c) = 0 := by
  rw [← f3_add]
  apply f3_eq_zero.2
  omega

/-- If the line with the terms applied is in the span (and every term's line is), so is the
line itself: it is the result minus the terms. -/
theorem span_unapply {C : Nat} {Q : Piv} (lines : Array Line) :
    ∀ (ts : List (Nat × Nat)) (f : Form) (r : Nat), Dj f →
      (∀ t ∈ ts, Dj (((lines[t.2]?).getD default).p, ((lines[t.2]?).getD default).q) ∧
        InSpan C Q ((lines[t.2]?).getD default)) →
      InSpan C Q ⟨(applyT lines ts f).1, (applyT lines ts f).2, applyR lines ts r⟩ →
      InSpan C Q ⟨f.1, f.2, r⟩ := by
  intro ts
  induction ts with
  | nil => intro f r _ _ h; exact h
  | cons t ts ih =>
    intro f r hf hts h
    obtain ⟨c, j⟩ := t
    obtain ⟨hPd, hPs⟩ := hts (c, j) (by simp)
    have hf' := dj_add hf (dj_scale hPd c)
    have h' := ih _ _ hf' (fun t ht => hts t (List.mem_cons_of_mem _ ht)) h
    have h2 := span_comb h' hPs hf' hPd (2 * c)
    refine span_congr h2 (fun t _ => ?_) ?_
    · show cv (addF (addF f (scaleF c (((lines[j]?).getD default).p, ((lines[j]?).getD default).q)))
          (scaleF (2 * c) (((lines[j]?).getD default).p, ((lines[j]?).getD default).q))) t = cv f t
      rw [cv_add hf' (dj_scale hPd _), cv_scale hPd, cv_add hf (dj_scale hPd c), cv_scale hPd]
      have := f3_c_dbl c
      grind
    · show f3 (r + c * ((lines[j]?).getD default).r + 2 * c * ((lines[j]?).getD default).r) = f3 r
      rw [f3_add, f3_add, f3_mul, f3_mul]
      have := f3_c_dbl c
      grind

/-! ## The loop's state -/

/-- The loop's pivot table: the line at column k's pivot slot. -/
def pivs (st : St) : Piv := fun k =>
  match st.pivotOf[k]? with
  | some (some j) => st.lines[j]?
  | _ => none

theorem pivs_eq {st : St} {k j : Nat} (h : st.pivotOf[k]? = some (some j)) :
    pivs st k = st.lines[j]? := by
  simp [pivs, h]

theorem pivs_some {st : St} {k : Nat} {P : Line} (h : pivs st k = some P) :
    ∃ j, st.pivotOf[k]? = some (some j) ∧ st.lines[j]? = some P := by
  unfold pivs at h
  split at h
  · rename_i j hj
    exact ⟨j, hj, h⟩
  · cases h

/-- What the loop keeps true while it has not found 0 = r. -/
structure Good (C d : Nat) (degOf : Array Nat) (st : St) : Prop where
  piv : PivOK C st.lines st.pivotOf
  dj : ∀ (i : Nat) (h : i < st.lines.size), Dj (st.lines[i].p, st.lines[i].q)
  low : ∀ (i : Nat) (h : i < st.lines.size), Low C (st.lines[i].p, st.lines[i].q)
  qpiv : ∀ (t : Nat) (h : t < st.queue.size), ∃ k : Nat,
    st.pivotOf[k]? = some (some st.queue[t]) ∧ (degOf[k]?).getD d < d
  queued : ∀ (k j : Nat), st.pivotOf[k]? = some (some j) → (degOf[k]?).getD d < d →
    j ∈ st.queue.toList
  qnodup : st.queue.toList.Nodup

/-- The loop only adds: lines are appended, pivot slots and queue entries are kept. -/
structure Grows (st st' : St) : Prop where
  lines : ∀ i, i < st.lines.size → st'.lines[i]? = st.lines[i]?
  lines_size : st.lines.size ≤ st'.lines.size
  piv : ∀ (k j : Nat), st.pivotOf[k]? = some (some j) → st'.pivotOf[k]? = some (some j)
  queue : ∀ t, t < st.queue.size → st'.queue[t]? = st.queue[t]?
  queue_size : st.queue.size ≤ st'.queue.size

theorem Grows.refl (st : St) : Grows st st :=
  ⟨fun _ _ => rfl, Nat.le_refl _, fun _ _ h => h, fun _ _ => rfl, Nat.le_refl _⟩

theorem Grows.trans {st st' st'' : St} (h₁ : Grows st st') (h₂ : Grows st' st'') :
    Grows st st'' :=
  ⟨fun i hi => (h₂.lines i (Nat.lt_of_lt_of_le hi h₁.lines_size)).trans (h₁.lines i hi),
   Nat.le_trans h₁.lines_size h₂.lines_size,
   fun k j h => h₂.piv k j (h₁.piv k j h),
   fun t ht => (h₂.queue t (Nat.lt_of_lt_of_le ht h₁.queue_size)).trans (h₁.queue t ht),
   Nat.le_trans h₁.queue_size h₂.queue_size⟩

/-- Pivots of a good state point at lines. -/
theorem Good.piv_lt {C d : Nat} {degOf : Array Nat} {st : St} (hg : Good C d degOf st)
    {k j : Nat} (h : st.pivotOf[k]? = some (some j)) : j < st.lines.size :=
  hg.piv.idx k j h

theorem Grows.pivs {C d : Nat} {degOf : Array Nat} {st st' : St} (hg : Good C d degOf st)
    (h : Grows st st') : ∀ k P, pivs st k = some P → pivs st' k = some P := by
  intro k P hk
  obtain ⟨j, hj, hl⟩ := pivs_some hk
  rw [pivs_eq (h.piv k j hj), h.lines j (hg.piv_lt hj), hl]

theorem leads_of_good {C d : Nat} {degOf : Array Nat} {st : St} (hg : Good C d degOf st) :
    Leads (pivs st) := by
  intro k P hk
  obtain ⟨j, hj, hl⟩ := pivs_some hk
  have := hg.piv.lead k j hj
  rw [hl] at this
  simpa using this

theorem pivs_dj {C d : Nat} {degOf : Array Nat} {st : St} (hg : Good C d degOf st)
    {k : Nat} {P : Line} (hk : pivs st k = some P) : Dj (P.p, P.q) := by
  obtain ⟨j, hj, hl⟩ := pivs_some hk
  have := hg.piv.dj k j hj
  rw [hl] at this
  simpa using this

theorem pivOK_push {C : Nat} {lines : Array Line} {pivotOf : Array (Option Nat)}
    (h : PivOK C lines pivotOf) (L : Line) : PivOK C (lines.push L) pivotOf := by
  have hk : ∀ (k j : Nat), pivotOf[k]? = some (some j) → (lines.push L)[j]? = lines[j]? := by
    intro k j hkj
    have := h.idx k j hkj
    rw [Array.getElem?_push, if_neg (by omega)]
  refine ⟨h.size, fun k j hkj => ?_, fun k j hkj => ?_, fun k j hkj => ?_, fun k j hkj => ?_⟩
  · have := h.idx k j hkj
    simp only [Array.size_push]
    omega
  · rw [hk k j hkj]
    exact h.dj k j hkj
  · rw [hk k j hkj]
    exact h.low k j hkj
  · rw [hk k j hkj]
    exact h.lead k j hkj

/-! ## `settle` -/

/-- A state whose lines grew (old lines kept, new lines well formed) and whose pivots and queue
did not change is still good. -/
theorem good_lines {C d : Nat} {degOf : Array Nat} {st st' : St} (hg : Good C d degOf st)
    (hp : st'.pivotOf = st.pivotOf) (hq : st'.queue = st.queue)
    (hpre : ∀ i, i < st.lines.size → st'.lines[i]? = st.lines[i]?)
    (hsz : st.lines.size ≤ st'.lines.size)
    (hnew : ∀ (i : Nat) (h : i < st'.lines.size), st.lines.size ≤ i →
      Dj (st'.lines[i].p, st'.lines[i].q) ∧ Low C (st'.lines[i].p, st'.lines[i].q)) :
    Good C d degOf st' := by
  have hold : ∀ (i : Nat) (h : i < st.lines.size), st'.lines[i]'(by omega) = st.lines[i] := by
    intro i h
    have := hpre i h
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem h] at this
    exact Option.some.inj this
  have hpl : ∀ (k j : Nat), st.pivotOf[k]? = some (some j) → st'.lines[j]? = st.lines[j]? :=
    fun k j h => hpre j (hg.piv_lt h)
  refine ⟨⟨by rw [hp]; exact hg.piv.size, fun k j h => ?_, fun k j h => ?_, fun k j h => ?_,
    fun k j h => ?_⟩, fun i h => ?_, fun i h => ?_, ?_, ?_, ?_⟩
  · rw [hp] at h
    have := hg.piv_lt h
    omega
  · rw [hp] at h
    rw [hpl k j h]
    exact hg.piv.dj k j h
  · rw [hp] at h
    rw [hpl k j h]
    exact hg.piv.low k j h
  · rw [hp] at h
    rw [hpl k j h]
    exact hg.piv.lead k j h
  · by_cases hi : i < st.lines.size
    · rw [hold i hi]
      exact hg.dj i hi
    · exact (hnew i h (by omega)).1
  · by_cases hi : i < st.lines.size
    · rw [hold i hi]
      exact hg.low i hi
    · exact (hnew i h (by omega)).2
  · intro t ht
    simp only [hq] at ht ⊢
    rw [hp]
    exact hg.qpiv t ht
  · intro k j h hd
    rw [hp] at h
    rw [hq]
    exact hg.queued k j h hd
  · rw [hq]
    exact hg.qnodup

/-- **`settle`.** The step's final line M (at `fin`) is either 0 = r (the loop finds r ≠ 0, or
drops 0 = 0), or a line whose leading column has an empty slot: it becomes that slot's pivot,
queued when its degree is below d. Either way, whatever M's being in the span implies for the
step's own line L holds: L ends up in the span. -/
theorem settle_spec {C d : Nat} {degOf : Array Nat} {st : St} (hg : Good C d degOf st)
    (hnf : st.found = false) {lines : Array Line} {steps : Array Step} {fin : Nat} {L : Line}
    (hpre : ∀ i, i < st.lines.size → lines[i]? = st.lines[i]?)
    (hsz : st.lines.size ≤ lines.size)
    (hnew : ∀ (i : Nat) (h : i < lines.size), st.lines.size ≤ i →
      Dj (lines[i].p, lines[i].q) ∧ Low C (lines[i].p, lines[i].q))
    (hfin : fin < lines.size) (hfin' : st.lines.size ≤ fin)
    (hend : (lines[fin].p ||| lines[fin].q = 0) ∨
      st.pivotOf[Nat.log2 (lines[fin].p ||| lines[fin].q)]? = some none)
    (hun : ∀ Q : Piv, (∀ k P, pivs st k = some P → Q k = some P) → InSpan C Q lines[fin] →
      InSpan C Q L) :
    (settle degOf d st lines steps fin).found = true ∨
    ((settle degOf d st lines steps fin).found = false ∧
      Good C d degOf (settle degOf d st lines steps fin) ∧
      InSpan C (pivs (settle degOf d st lines steps fin)) L ∧
      Grows st (settle degOf d st lines steps fin)) := by
  have hM : (lines[fin]?).getD default = lines[fin] := by simp [hfin]
  obtain ⟨hMd, hMl⟩ := hnew fin hfin hfin'
  have hgrow : ∀ st' : St, st'.lines = lines → st'.queue.size = st.queue.size ∨
      st'.queue = st.queue.push fin → (∀ t, t < st.queue.size → st'.queue[t]? = st.queue[t]?) →
      (∀ (k j : Nat), st.pivotOf[k]? = some (some j) → st'.pivotOf[k]? = some (some j)) →
      Grows st st' := by
    intro st' hl hq hqp hp
    refine ⟨fun i hi => by rw [hl]; exact hpre i hi, by rw [hl]; exact hsz, hp, hqp, ?_⟩
    rcases hq with hq | hq
    · omega
    · rw [hq, Array.size_push]
      omega
  unfold settle
  simp only [hM]
  by_cases hz : lines[fin].p ||| lines[fin].q = 0
  · rw [if_pos hz]
    by_cases hr : lines[fin].r % 3 = 0
    · right
      have hfound : (lines[fin].r % 3 != 0) = false := by simp [hr]
      have hgood : Good C d degOf { st with lines := lines, steps := steps, found := lines[fin].r % 3 != 0 } :=
        good_lines hg rfl rfl hpre hsz hnew
      have hgr : Grows st { st with lines := lines, steps := steps, found := lines[fin].r % 3 != 0 } :=
        hgrow _ rfl (Or.inl rfl) (fun _ _ => rfl) (fun _ _ h => h)
      refine ⟨hfound, hgood, ?_, hgr⟩
      apply hun _ (hgr.pivs hg)
      -- 0 = 0 is in every span
      refine ⟨fun _ => 0, fun t ht => ?_, ?_⟩
      · have h0 := (form_zero_iff hMd hMl).1 hz t ht
        have hps : ∀ m, psum (pivs { st with lines := lines, steps := steps, found := lines[fin].r % 3 != 0 }) (fun _ => 0) t m = 0 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            simp only [psum, ih, pterm]
            split <;> simp
        rw [hps]
        exact (cv_zero_iff t).2 h0
      · have hrs : ∀ m, rsum (pivs { st with lines := lines, steps := steps, found := lines[fin].r % 3 != 0 }) (fun _ => 0) m = 0 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih =>
            simp only [rsum, ih, rterm]
            split <;> simp
        rw [hrs]
        exact f3_eq_zero.2 hr
    · left
      simp [hr]
  · rw [if_neg hz]
    have hslot := hend.resolve_left hz
    rw [hslot]
    right
    -- the new pivot at the leading column ℓ
    obtain ⟨hℓC, hℓne, hℓabove⟩ := lead_spec hMd hMl hz
    dsimp only at hℓC hℓne hℓabove
    have hsize : st.pivotOf.size = C := hg.piv.size
    have hset : ∀ k, (st.pivotOf.set! (Nat.log2 (lines[fin].p ||| lines[fin].q)) (some fin))[k]? =
        if k = Nat.log2 (lines[fin].p ||| lines[fin].q) then some (some fin) else st.pivotOf[k]? := by
      intro k
      rw [Array.set!_eq_setIfInBounds]
      by_cases hk : k = Nat.log2 (lines[fin].p ||| lines[fin].q)
      · rw [if_pos hk, hk, Array.getElem?_setIfInBounds_self_of_lt (by omega)]
      · rw [if_neg hk, Array.getElem?_setIfInBounds_ne (Ne.symm hk)]
    have hold : ∀ (k j : Nat), st.pivotOf[k]? = some (some j) →
        k ≠ Nat.log2 (lines[fin].p ||| lines[fin].q) := by
      intro k j h hk
      rw [hk, hslot] at h
      cases h
    -- facts used by all three goals
    have hlines : ∀ (i : Nat) (h : i < lines.size),
        Dj (lines[i].p, lines[i].q) ∧ Low C (lines[i].p, lines[i].q) := by
      intro i h
      by_cases hi : i < st.lines.size
      · have e : lines[i] = st.lines[i] := by
          have := hpre i hi
          rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem hi] at this
          exact Option.some.inj this
        rw [e]
        exact ⟨hg.dj i hi, hg.low i hi⟩
      · exact hnew i h (by omega)
    have hqlt : ∀ (t : Nat) (h : t < st.queue.size), st.queue[t] < st.lines.size := by
      intro t h
      obtain ⟨k, hk, -⟩ := hg.qpiv t h
      exact hg.piv_lt hk
    have hfinq : fin ∉ st.queue.toList := by
      intro hm
      obtain ⟨t, ht, he⟩ := List.getElem_of_mem hm
      simp only [Array.length_toList, Array.getElem_toList] at ht he
      have := hqlt t ht
      omega
    have hspan : InSpan C (pivs { st with lines := lines, steps := steps, pivotOf := st.pivotOf.set! (Nat.log2 (lines[fin].p ||| lines[fin].q)) (some fin), queue := if (degOf[Nat.log2 (lines[fin].p ||| lines[fin].q)]?).getD d < d then st.queue.push fin else st.queue }) lines[fin] := by
      apply span_pivot hℓC
      show (match (st.pivotOf.set! _ (some fin))[Nat.log2 (lines[fin].p ||| lines[fin].q)]? with
        | some (some j) => lines[j]?
        | _ => none) = some lines[fin]
      rw [hset, if_pos rfl]
      simp [hfin]
    by_cases hlow : (degOf[Nat.log2 (lines[fin].p ||| lines[fin].q)]?).getD d < d
    · simp only [hlow, if_true] at hspan ⊢
      have hgood : Good C d degOf { st with lines := lines, steps := steps, pivotOf := st.pivotOf.set! (Nat.log2 (lines[fin].p ||| lines[fin].q)) (some fin), queue := st.queue.push fin } := by
        refine ⟨⟨?_, fun k j h => ?_, fun k j h => ?_, fun k j h => ?_, fun k j h => ?_⟩,
          fun i h => (hlines i h).1, fun i h => (hlines i h).2, fun t ht => ?_, fun k j h hd => ?_, ?_⟩
        · simp [hsize]
        · simp only [hset] at h
          split at h
          · cases h
            exact hfin
          · have := hg.piv_lt h
            show j < lines.size
            omega
        · simp only [hset] at h
          split at h
          · cases h
            simpa [hfin] using hMd
          · rw [hpre j (hg.piv_lt h)]
            exact hg.piv.dj k j h
        · simp only [hset] at h
          split at h
          · cases h
            simpa [hfin] using hMl
          · rw [hpre j (hg.piv_lt h)]
            exact hg.piv.low k j h
        · simp only [hset] at h
          split at h
          · rename_i hk
            cases h
            subst hk
            simp only [hfin, Option.getD_some, getElem?_pos]
            exact ⟨fun h0 => hℓne ((cv_zero_iff _).1 h0), fun t ht => (cv_zero_iff t).2 (hℓabove t ht)⟩
          · rw [hpre j (hg.piv_lt h)]
            exact hg.piv.lead k j h
        · simp only [Array.size_push] at ht
          by_cases htq : t < st.queue.size
          · obtain ⟨k, hk, hd⟩ := hg.qpiv t htq
            refine ⟨k, ?_, hd⟩
            simp only [hset, if_neg (hold k _ hk)]
            simp only [Array.getElem_push_lt htq]
            exact hk
          · have : t = st.queue.size := by omega
            subst this
            refine ⟨Nat.log2 (lines[fin].p ||| lines[fin].q), ?_, hlow⟩
            show (st.pivotOf.set! (Nat.log2 (lines[fin].p ||| lines[fin].q)) (some fin))[Nat.log2 (lines[fin].p ||| lines[fin].q)]? = some (some (st.queue.push fin)[st.queue.size])
            rw [hset, if_pos rfl, Array.getElem_push_eq]
        · simp only [hset] at h
          split at h
          · rename_i hk
            cases h
            simp
          · simp only [Array.toList_push, List.mem_append]
            exact Or.inl (hg.queued k j h hd)
        · simp only [Array.toList_push]
          exact List.nodup_append.2 ⟨hg.qnodup, by simp,
            fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hfinq ha⟩
      have hgr : Grows st { st with lines := lines, steps := steps, pivotOf := st.pivotOf.set! (Nat.log2 (lines[fin].p ||| lines[fin].q)) (some fin), queue := st.queue.push fin } :=
        hgrow _ rfl (Or.inr rfl)
          (fun t ht => by simp [Array.getElem?_push, Nat.ne_of_lt ht])
          (fun k j hk => by simp only [hset, if_neg (hold k j hk)]; exact hk)
      exact ⟨hnf, hgood, hun _ (hgr.pivs hg) hspan, hgr⟩
    · simp only [hlow, if_false] at hspan ⊢
      have hgood : Good C d degOf { st with lines := lines, steps := steps, pivotOf := st.pivotOf.set! (Nat.log2 (lines[fin].p ||| lines[fin].q)) (some fin), queue := st.queue } := by
        refine ⟨⟨?_, fun k j h => ?_, fun k j h => ?_, fun k j h => ?_, fun k j h => ?_⟩,
          fun i h => (hlines i h).1, fun i h => (hlines i h).2, fun t ht => ?_, fun k j h hd => ?_, hg.qnodup⟩
        · simp [hsize]
        · simp only [hset] at h
          split at h
          · cases h
            exact hfin
          · have := hg.piv_lt h
            show j < lines.size
            omega
        · simp only [hset] at h
          split at h
          · cases h
            simpa [hfin] using hMd
          · rw [hpre j (hg.piv_lt h)]
            exact hg.piv.dj k j h
        · simp only [hset] at h
          split at h
          · cases h
            simpa [hfin] using hMl
          · rw [hpre j (hg.piv_lt h)]
            exact hg.piv.low k j h
        · simp only [hset] at h
          split at h
          · rename_i hk
            cases h
            subst hk
            simp only [hfin, Option.getD_some, getElem?_pos]
            exact ⟨fun h0 => hℓne ((cv_zero_iff _).1 h0), fun t ht => (cv_zero_iff t).2 (hℓabove t ht)⟩
          · rw [hpre j (hg.piv_lt h)]
            exact hg.piv.lead k j h
        · obtain ⟨k, hk, hd⟩ := hg.qpiv t ht
          refine ⟨k, ?_, hd⟩
          simp only [hset, if_neg (hold k _ hk)]
          exact hk
        · simp only [hset] at h
          split at h
          · rename_i hk
            subst hk
            exact absurd hd hlow
          · exact hg.queued k j h hd
      have hgr : Grows st { st with lines := lines, steps := steps, pivotOf := st.pivotOf.set! (Nat.log2 (lines[fin].p ||| lines[fin].q)) (some fin), queue := st.queue } :=
        hgrow _ rfl (Or.inl rfl) (fun _ _ => rfl)
          (fun k j hk => by simp only [hset, if_neg (hold k j hk)]; exact hk)
      exact ⟨hnf, hgood, hun _ (hgr.pivs hg) hspan, hgr⟩

end PCLink
