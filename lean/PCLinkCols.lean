import PCLinkMain
import PCLinkSort

/-!
# Program link: the column facts, and the link with no assumption

`PCLinkMain.answerT_complete` assumes `ColFacts` about the program's columns. This file proves
them for `PCCert.columns` and `PCCert.indexOf`:

* `monosUpTo_toList`: `monosUpTo k D` lists the monomials level by level (`level L`: those with
  L variables, each built from its first L − 1 variables by adding one more variable after the
  last). Every reduced monomial in vertices below k of degree ≤ D appears exactly once
  (`acc_sound`, `acc_complete`, `acc_nodup`).
* `columns` keeps the nonempty ones and sorts them by degree (`qsort_perm`, `qsort_sorted`).
* `findCol_indexOf`: `indexOf` finds each column at its own index.

**`answerT_complete'`**: for every graph with no loops and vertices below G.n, at every degree
d ≥ 2, if the rules refute G at degree d, the program answers "no coloring".
-/

namespace PCLink

open PCCert
open Integrator (Graph Mono monoDeg monosUpTo)

/-! ## Lists and loops -/

theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (h1 : ∀ x ∈ l, (f x).Nodup) (h2 : l.Pairwise (fun x y => ∀ b ∈ f x, b ∉ f y)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [List.flatMap_cons]
    rw [List.pairwise_cons] at h2
    refine List.nodup_append.2 ⟨h1 x (List.mem_cons_self ..),
      ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) h2.2, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.1 hb
    exact h2.1 y hy a ha hby

theorem ite_yield {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then (pure (ForInStep.yield x) : Id (ForInStep β)) else pure (ForInStep.yield y)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

theorem foldl_push_if {β γ : Type} (c : γ → Prop) [DecidablePred c] (h : γ → β) :
    ∀ (l : List γ) (b : Array β),
      (List.foldl (fun b a => if c a then b.push (h a) else b) b l).toList =
        b.toList ++ l.filterMap (fun a => if c a then some (h a) else none)
  | [], b => by simp
  | a :: l, b => by
    simp only [List.foldl_cons, List.filterMap_cons]
    by_cases hc : c a
    · simp only [hc, ↓reduceIte]
      rw [foldl_push_if c h l (b.push (h a))]
      simp
    · simp only [hc, ↓reduceIte]
      rw [foldl_push_if c h l b]

theorem foldl_inv {σ : Type} (F : σ → Nat → σ) (P : Nat → σ → Prop) (Q : σ → Prop)
    (hF : ∀ L s a, P L s → P (L + 1) (F s a)) :
    ∀ (l : List Nat) (L : Nat) (s : σ), P L s → (∀ s', P (L + l.length) s' → Q s') →
      Q (l.foldl F s)
  | [], L, s, h, hQ => hQ s h
  | a :: l, L, s, h, hQ => by
    rw [List.foldl_cons]
    exact foldl_inv F P Q hF l (L + 1) (F s a) (hF L s a h)
      (fun s' h' => hQ s' (by rw [List.length_cons]; rwa [Nat.add_right_comm, Nat.add_assoc] at h'))

/-! ## `indexOf` -/

theorem indexOf_eq (cols : Array Mono) :
    indexOf cols = (List.range' 0 cols.size).foldl (fun idx i => idx.insert cols[i]! i) {} := by
  unfold indexOf
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind,
    List.forIn_pure_yield_eq_foldl, Id.run_pure, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]

theorem foldl_insert (cols : Array Mono) (hnd : cols.toList.Nodup) :
    ∀ m, ∀ (_ : m ≤ cols.size), ∀ t (ht : t < m),
      ((List.range' 0 m).foldl (fun idx i => idx.insert cols[i]! i)
        ({} : Std.HashMap Mono Nat))[cols[t]'(by omega)]? = some t := by
  intro m
  induction m with
  | zero => intro _ t ht; omega
  | succ m ih =>
    intro hm t ht
    rw [List.range'_concat, List.foldl_append]
    simp only [Nat.zero_add, Nat.one_mul, List.foldl_cons, List.foldl_nil]
    rw [Std.HashMap.getElem?_insert]
    by_cases htm : t = m
    · subst htm
      rw [getElem!_pos cols t (by omega)]
      simp
    · have hne : ¬ (cols[m]! == cols[t]) = true := by
        rw [beq_iff_eq, getElem!_pos cols m (by omega)]
        intro heq
        have h1 : cols.toList[m]'(by simp; omega) = cols.toList[t]'(by simp; omega) := by
          rw [Array.getElem_toList, Array.getElem_toList]
          exact heq
        have := (List.getElem_inj hnd).1 h1
        omega
      rw [if_neg hne]
      exact ih (by omega) t (by omega)

/-- **`indexOf` finds each column at its own index** (the columns being distinct). -/
theorem findCol_indexOf (cols : Array Mono) (hnd : cols.toList.Nodup) (t : Nat)
    (ht : t < cols.size) : findCol cols (indexOf cols) cols[t] = some t := by
  unfold findCol
  rw [Std.HashMap.get?_eq_getElem?, indexOf_eq,
    foldl_insert cols hnd cols.size (Nat.le_refl _) t ht]
  simp [ht]

/-! ## `monosUpTo` -/

/-- The entries for the next variable v after a monomial t: e = 1, 2 while the degree stays ≤ D. -/
def extV (D : Nat) (t : Mono) (v : Nat) : List (Mono × Nat) :=
  [1, 2].filterMap (fun e => if monoDeg t + e ≤ D then some (t ++ [(v, e)], v + 1) else none)

/-- The entries one frontier entry adds: every next variable from x.2 to k − 1. -/
def ext (k D : Nat) (x : Mono × Nat) : List (Mono × Nat) :=
  (List.range' x.2 (k - x.2)).flatMap (extV D x.1)

/-- The monomials with L variables, each with the first variable allowed after it. -/
def level (k D : Nat) : Nat → List (Mono × Nat)
  | 0 => [([], 0)]
  | L + 1 => (level k D L).flatMap (ext k D)

/-- All monomials with at most L variables, level by level. -/
def acc (k D : Nat) : Nat → List Mono
  | 0 => [[]]
  | L + 1 => acc k D L ++ (level k D (L + 1)).map (·.1)

theorem foldl_v (k D : Nat) (x : Mono × Nat) : ∀ (l : List Nat) (b : Array (Mono × Nat)),
    (List.foldl (fun b v => List.foldl (fun b e =>
        if monoDeg x.1 + e ≤ D then b.push (x.1 ++ [(v, e)], v + 1) else b) b [1, 2]) b l).toList =
      b.toList ++ l.flatMap (extV D x.1)
  | [], b => by simp
  | v :: l, b => by
    rw [List.foldl_cons, foldl_v k D x l]
    rw [foldl_push_if (fun e => monoDeg x.1 + e ≤ D)
      (fun e => (x.1 ++ [(v, e)], v + 1)), List.flatMap_cons, List.append_assoc]
    rfl

theorem foldl_fr (k D : Nat) : ∀ (l : List (Mono × Nat)) (b : Array (Mono × Nat)),
    (List.foldl (fun b x => List.foldl (fun b v => List.foldl (fun b e =>
        if monoDeg x.1 + e ≤ D then b.push (x.1 ++ [(v, e)], v + 1) else b) b [1, 2]) b
        (List.range' x.2 (k - x.2))) b l).toList = b.toList ++ l.flatMap (ext k D)
  | [], b => by simp
  | x :: l, b => by
    rw [List.foldl_cons, foldl_fr k D l]
    rw [foldl_v k D x, List.flatMap_cons, List.append_assoc]
    rfl

/-- **`monosUpTo`, level by level.** -/
theorem monosUpTo_toList (k D : Nat) : (monosUpTo k D).toList = acc k D D := by
  unfold monosUpTo
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, pure_bind, ite_yield,
    List.forIn_pure_yield_eq_foldl, Array.forIn_pure_yield_eq_foldl, Id.run_pure,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine foldl_inv _ (fun L (s : MProd (Array (Mono × Nat)) (Array Mono)) =>
      s.fst.toList = level k D L ∧ s.snd.toList = acc k D L)
    (fun (s : MProd (Array (Mono × Nat)) (Array Mono)) => s.snd.toList = acc k D D)
    ?_ _ 0 _ ⟨rfl, rfl⟩ ?_
  · intro L s a h
    obtain ⟨h1, h2⟩ := h
    have hstep : ∀ fr : Array (Mono × Nat), (Array.foldl
        (fun (b : Array (Mono × Nat)) (x : Mono × Nat) => List.foldl (fun b v =>
        List.foldl (fun b e => if monoDeg x.1 + e ≤ D then b.push (x.1 ++ [(v, e)], v + 1)
          else b) b [1, 2]) b (List.range' x.2 (k - x.2))) #[] fr).toList =
        fr.toList.flatMap (ext k D) := by
      intro fr
      rw [← Array.foldl_toList, foldl_fr]
      simp
    refine ⟨?_, ?_⟩
    · show (Array.foldl _ #[] s.fst).toList = _
      rw [hstep, h1]
      rfl
    · show (s.snd ++ Array.map (fun (x : Mono × Nat) => x.fst) (Array.foldl _ #[] s.fst)).toList = _
      rw [Array.toList_append, Array.toList_map, hstep, h1, h2]
      rfl
  · intro s hs
    rw [List.length_range', Nat.zero_add] at hs
    exact hs.2

/-! ### What the levels contain -/

/-- One more than the largest variable (0 for the empty monomial). -/
def nextVar (t : Mono) : Nat := t.foldr (fun q a => max (q.1 + 1) a) 0

theorem nextVar_le_iff (t : Mono) (v : Nat) : nextVar t ≤ v ↔ ∀ q ∈ t, q.1 < v := by
  induction t with
  | nil => simp [nextVar]
  | cons q t ih =>
    simp only [nextVar, List.foldr_cons, List.forall_mem_cons] at ih ⊢
    rw [← ih]
    constructor
    · intro h
      exact ⟨by omega, by omega⟩
    · intro h
      omega

theorem nextVar_append (t : Mono) (v e : Nat) :
    nextVar (t ++ [(v, e)]) = max (nextVar t) (v + 1) := by
  induction t with
  | nil => simp [nextVar]
  | cons q t ih =>
    simp only [List.cons_append, nextVar, List.foldr_cons] at ih ⊢
    rw [ih]
    omega

theorem monoDeg_append_single (t : Mono) (x : Nat × Nat) :
    monoDeg (t ++ [x]) = monoDeg t + x.2 := by
  unfold monoDeg
  rw [List.foldl_append]
  simp

theorem length_le_deg {m : Mono} (hm : ∀ p ∈ m, p.2 = 1 ∨ p.2 = 2) : m.length ≤ monoDeg m := by
  induction m with
  | nil => simp [monoDeg_nil]
  | cons p m ih =>
    rw [monoDeg_cons, List.length_cons]
    have h1 := hm p (List.mem_cons_self ..)
    have h2 := ih (fun q hq => hm q (List.mem_cons_of_mem _ hq))
    omega

theorem mem_extV {D : Nat} {t : Mono} {v : Nat} {x : Mono × Nat} :
    x ∈ extV D t v ↔ ∃ e, (e = 1 ∨ e = 2) ∧ monoDeg t + e ≤ D ∧ x = (t ++ [(v, e)], v + 1) := by
  unfold extV
  simp only [List.mem_filterMap, List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨e, he, hx⟩
    split at hx
    · rename_i hc
      cases hx
      exact ⟨e, he, hc, rfl⟩
    · cases hx
  · rintro ⟨e, he, hc, rfl⟩
    exact ⟨e, he, by simp [hc]⟩

theorem mem_ext {k D : Nat} {y x : Mono × Nat} : x ∈ ext k D y ↔
    ∃ v e, y.2 ≤ v ∧ v < k ∧ (e = 1 ∨ e = 2) ∧ monoDeg y.1 + e ≤ D ∧
      x = (y.1 ++ [(v, e)], v + 1) := by
  unfold ext
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hx⟩
    rw [List.mem_range'_1] at hv
    obtain ⟨e, he, hc, rfl⟩ := mem_extV.1 hx
    exact ⟨v, e, hv.1, by omega, he, hc, rfl⟩
  · rintro ⟨v, e, h1, h2, he, hc, rfl⟩
    exact ⟨v, List.mem_range'_1.2 ⟨h1, by omega⟩, mem_extV.2 ⟨e, he, hc, rfl⟩⟩

theorem level_sound (k D : Nat) : ∀ L, ∀ x ∈ level k D L,
    ValidMono x.1 ∧ VarsIn 0 k x.1 ∧ monoDeg x.1 ≤ D ∧ x.1.length = L ∧ x.2 = nextVar x.1
  | 0, x, hx => by
    simp only [level, List.mem_singleton] at hx
    subst hx
    exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp [VarsIn], Nat.zero_le _, rfl, rfl⟩
  | L + 1, x, hx => by
    simp only [level, List.mem_flatMap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    obtain ⟨hv, hvars, hdeg, hlen, hnext⟩ := level_sound k D L y hy
    obtain ⟨v, e, h1, h2, h3, h4, rfl⟩ := mem_ext.1 hxy
    have hlt : ∀ q ∈ y.1, q.1 < v := (nextVar_le_iff y.1 v).1 (by omega)
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact List.pairwise_append.2 ⟨hv.1, List.pairwise_singleton _ _, fun a ha b hb => by
        rcases List.mem_singleton.1 hb with rfl
        exact hlt a ha⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hv.2 p hp
      · rcases List.mem_singleton.1 hp with rfl
        exact h3
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hvars p hp
      · rcases List.mem_singleton.1 hp with rfl
        exact ⟨Nat.zero_le _, h2⟩
    · show monoDeg (y.1 ++ [(v, e)]) ≤ D
      rw [monoDeg_append_single]
      exact h4
    · show (y.1 ++ [(v, e)]).length = L + 1
      simp [hlen]
    · show v + 1 = nextVar (y.1 ++ [(v, e)])
      rw [nextVar_append]
      omega

theorem level_complete (k D : Nat) : ∀ L (t : Mono), ValidMono t → VarsIn 0 k t →
    monoDeg t ≤ D → t.length = L → (t, nextVar t) ∈ level k D L
  | 0, t, _, _, _, hl => by
    have : t = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp [level, nextVar]
  | L + 1, t, hv, hvars, hdeg, hl => by
    rcases List.eq_nil_or_concat t with h | ⟨t0, x, rfl⟩
    · subst h
      simp at hl
    · rw [List.concat_eq_append] at hv hvars hdeg hl ⊢
      obtain ⟨a, b⟩ := x
      have hp := List.pairwise_append.1 hv.1
      have hv0 : ValidMono t0 := ⟨hp.1, fun p hp' => hv.2 p (List.mem_append_left _ hp')⟩
      have hab := hv.2 (a, b) (List.mem_append_right _ (List.mem_singleton_self _))
      have hvars0 : VarsIn 0 k t0 := fun p hp' => hvars p (List.mem_append_left _ hp')
      have hak := hvars (a, b) (List.mem_append_right _ (List.mem_singleton_self _))
      rw [monoDeg_append_single] at hdeg
      simp only [List.length_append, List.length_singleton] at hl
      have hlt : ∀ q ∈ t0, q.1 < a := fun q hq =>
        hp.2.2 q hq (a, b) (List.mem_singleton_self _)
      have hnv : nextVar t0 ≤ a := (nextVar_le_iff t0 a).2 hlt
      have ih := level_complete k D L t0 hv0 hvars0 (by simp only at hdeg; omega) (by omega)
      simp only [level, List.mem_flatMap]
      refine ⟨(t0, nextVar t0), ih, mem_ext.2 ⟨a, b, hnv, hak.2, hab, by simp only at hdeg ⊢; omega,
        ?_⟩⟩
      rw [nextVar_append]
      simp only [Prod.mk.injEq, true_and]
      omega

theorem ext_monos {k D : Nat} {y : Mono × Nat} {t : Mono} (h : t ∈ (ext k D y).map (·.1)) :
    t.dropLast = y.1 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨v, e, -, -, -, -, rfl⟩ := mem_ext.1 hx
  exact List.dropLast_concat

theorem extV_nodup (D : Nat) (t : Mono) (v : Nat) : ((extV D t v).map (·.1)).Nodup := by
  unfold extV
  by_cases h1 : monoDeg t + 1 ≤ D <;> by_cases h2 : monoDeg t + 2 ≤ D <;>
    simp [h1, h2]

theorem ext_nodup (k D : Nat) (y : Mono × Nat) : ((ext k D y).map (·.1)).Nodup := by
  unfold ext
  rw [List.map_flatMap]
  apply nodup_flatMap_of
  · intro v _
    exact extV_nodup D y.1 v
  · refine List.Pairwise.imp (fun {v v'} hne b hb hb' => ?_)
      (List.nodup_range' (s := y.2) (n := k - y.2))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨x', hx', hxx⟩ := List.mem_map.1 hb'
    obtain ⟨e, -, -, rfl⟩ := mem_extV.1 hx
    obtain ⟨e', -, -, rfl⟩ := mem_extV.1 hx'
    simp only [List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, and_true] at hxx
    exact hne hxx.1.symm

theorem level_nodup (k D : Nat) : ∀ L, ((level k D L).map (·.1)).Nodup
  | 0 => by simp [level]
  | L + 1 => by
    simp only [level, List.map_flatMap]
    apply nodup_flatMap_of
    · intro y _
      exact ext_nodup k D y
    · have h := level_nodup k D L
      unfold List.Nodup at h
      rw [List.pairwise_map] at h
      refine h.imp (fun {y y'} hne b hb hb' => ?_)
      exact hne ((ext_monos hb).symm.trans (ext_monos hb'))

theorem acc_sound (k D : Nat) : ∀ L, ∀ m ∈ acc k D L,
    ValidMono m ∧ VarsIn 0 k m ∧ monoDeg m ≤ D ∧ m.length ≤ L
  | 0, m, hm => by
    simp only [acc, List.mem_singleton] at hm
    subst hm
    exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp [VarsIn], Nat.zero_le _, Nat.le_refl _⟩
  | L + 1, m, hm => by
    simp only [acc, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨x, hx, rfl⟩
    · obtain ⟨a, b, c, e⟩ := acc_sound k D L m hm
      exact ⟨a, b, c, by omega⟩
    · obtain ⟨a, b, c, e, -⟩ := level_sound k D (L + 1) x hx
      exact ⟨a, b, c, by omega⟩

theorem acc_complete (k D : Nat) : ∀ L (m : Mono), ValidMono m → VarsIn 0 k m →
    monoDeg m ≤ D → m.length ≤ L → m ∈ acc k D L
  | 0, m, _, _, _, hl => by
    have : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [acc]
  | L + 1, m, hv, hvars, hdeg, hl => by
    simp only [acc, List.mem_append, List.mem_map]
    by_cases hlen : m.length ≤ L
    · exact Or.inl (acc_complete k D L m hv hvars hdeg hlen)
    · exact Or.inr ⟨(m, nextVar m), level_complete k D (L + 1) m hv hvars hdeg (by omega), rfl⟩

theorem acc_nodup (k D : Nat) : ∀ L, (acc k D L).Nodup
  | 0 => by simp [acc]
  | L + 1 => by
    simp only [acc]
    refine List.nodup_append.2 ⟨acc_nodup k D L, level_nodup k D (L + 1), ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (acc_sound k D L a ha).2.2.2
    obtain ⟨x, hx, hxa⟩ := List.mem_map.1 hb
    have h2 := (level_sound k D (L + 1) x hx).2.2.2.1
    rw [hxa] at h2
    omega

/-- **`monosUpTo` lists exactly the reduced monomials of degree ≤ D in vertices below k.** -/
theorem mem_monosUpTo {k D : Nat} {m : Mono} :
    m ∈ (monosUpTo k D).toList ↔ ValidMono m ∧ VarsIn 0 k m ∧ monoDeg m ≤ D := by
  rw [monosUpTo_toList]
  constructor
  · intro h
    obtain ⟨a, b, c, -⟩ := acc_sound k D D m h
    exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    exact acc_complete k D D m a b c (Nat.le_trans (length_le_deg a.2) c)

theorem monosUpTo_nodup (k D : Nat) : (monosUpTo k D).toList.Nodup := by
  rw [monosUpTo_toList]
  exact acc_nodup k D D

/-! ## The column facts -/

/-- **The program's columns satisfy everything the link needs.** -/
theorem colFacts (n d : Nat) : ColFacts n d (columns n d) (indexOf (columns n d)) := by
  have hperm : (columns n d).toList.Perm ((monosUpTo n d).toList.filter (!·.isEmpty)) := by
    rw [← Array.toList_filter]
    exact (qsort_perm monoDeg _).toList
  have hmem : ∀ m, m ∈ (columns n d).toList ↔
      (ValidMono m ∧ VarsIn 0 n m ∧ monoDeg m ≤ d) ∧ m ≠ [] := by
    intro m
    rw [hperm.mem_iff, List.mem_filter, mem_monosUpTo]
    simp
  have hnd : (columns n d).toList.Nodup := by
    rw [hperm.nodup_iff]
    exact List.Nodup.sublist List.filter_sublist (monosUpTo_nodup n d)
  have hin : ∀ t (ht : t < (columns n d).size), (columns n d)[t] ∈ (columns n d).toList :=
    fun t ht => Array.mem_toList_iff.2 (Array.getElem_mem ht)
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_, hnd⟩, ?_, ?_, ?_⟩
  · have := (hmem _).1 (hin t ht)
    exact ⟨this.1.1, this.1.2.1⟩
  · exact ((hmem _).1 (hin t ht)).2
  · intro m hv hne hvars hdeg
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 ((hmem m).2 ⟨⟨hv, hvars, hdeg⟩, hne⟩)
    refine ⟨i, by simpa using hi, ?_⟩
    rw [← Array.getElem_toList]
    exact he
  · intro s t hst ht
    exact qsort_sorted monoDeg _ s t _ ht hst
  · intro t ht
    exact findCol_indexOf _ hnd t ht

/-! ## The link -/

/-- **Program link.** For a graph with no loops and every edge's ends below G.n, at any degree
d ≥ 2: if the rules (`PCTight.Derives`) derive 1 = 0 from G's edge equations at degree d, the
program (`PCCertSize.answerT`) answers "no coloring" at degree d. -/
theorem answerT_complete' (G : Graph) (d : Nat) (hd : 2 ≤ d)
    (hloop : ∀ e ∈ G.edges.toList, e.1 ≠ e.2)
    (hvert : ∀ e ∈ G.edges.toList, e.1 < G.n ∧ e.2 < G.n)
    (h : PCTight.Derives d (PCTight.edgeEqs G.edges.toList) (.const 1)) :
    PCCertSize.answerT G d = true :=
  answerT_complete G d hd hloop hvert (colFacts G.n d) h

end PCLink
