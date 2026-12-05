import Lean

/-!
# Program link: `Array.qsort` sorts

`PCCert.columns` sorts the monomials by degree with `Array.qsort`. Lean's core library has no
lemmas about `qsort`, and its two helpers (`qsort.sort` and `qpartition.loop`) are private. A
small metaprogram below gives them public names (`qsSort`, `qsLoop`) and restates their
unfolding equations (`qsSort_eq`, `qsLoop_eq`), which Lean generates. Then, for any key:

* `qsort_perm`: the result is a permutation of the input;
* `qsort_sorted`: the keys of the result never decrease.

The proof follows the code: the partition loop keeps "below i: smaller than the pivot; from i
to k: not smaller", the median-of-three swap puts a not-smaller element before the pivot (so
the partition never returns the last index), and the two recursive sorts each sort their part.
-/

namespace PCLink

open Lean Meta in
run_meta do
  let base := Name.mkNum `_private.Init.Data.Array.QSort.Basic 0
  let pairs : List (Name × Name × Name) :=
    [(`PCLink.qsSort, base ++ `Array.qsort.sort, `PCLink.qsSort_eq),
     (`PCLink.qsLoop, base ++ `Array.qpartition.loop, `PCLink.qsLoop_eq)]
  for (alias, n, thm) in pairs do
    let info ← getConstInfo n
    let lvls := info.levelParams.map mkLevelParam
    addDecl <| .defnDecl {
      name := alias, levelParams := info.levelParams, type := info.type,
      value := mkConst n lvls, hints := .abbrev, safety := .safe }
    let some eqn ← getUnfoldEqnFor? n | throwError "no unfolding equation for {n}"
    let einfo ← getConstInfo eqn
    let ty := einfo.type.replace fun e =>
      if e.isConstOf n then some (mkConst alias e.constLevels!) else none
    addDecl <| .thmDecl {
      name := thm, levelParams := einfo.levelParams, type := ty,
      value := mkConst eqn (einfo.levelParams.map mkLevelParam) }

section QSort

variable {α : Type}

/-- Compare by a key: what `columns` passes to `qsort` (with the key `monoDeg`). -/
def ltK (key : α → Nat) (a b : α) : Bool := decide (key a < key b)

theorem ltK_iff (key : α → Nat) (a b : α) : ltK key a b = true ↔ key a < key b := by
  simp [ltK]

theorem swap_get {n : Nat} (as : Vector α n) {i j : Nat} (hi : i < n) (hj : j < n) (p : Nat)
    (hp : p < n) :
    (as.swap i j hi hj)[p] = if p = i then as[j] else if p = j then as[i] else as[p] :=
  Vector.getElem_swap hi hj hp

/-- r is a permutation of as that only moves entries inside [lo, hi]. -/
structure Moves {n : Nat} (lo hi : Nat) (as r : Vector α n) : Prop where
  perm : r.toArray.Perm as.toArray
  out : ∀ p (hp : p < n), (p < lo ∨ hi < p) → r[p] = as[p]
  src : ∀ p (hp : p < n), lo ≤ p → p ≤ hi →
    ∃ p', ∃ hp' : p' < n, lo ≤ p' ∧ p' ≤ hi ∧ r[p] = as[p']

theorem Moves.refl {n : Nat} (lo hi : Nat) (as : Vector α n) : Moves lo hi as as :=
  ⟨Array.Perm.refl _, fun _ _ _ => rfl, fun p hp h1 h2 => ⟨p, hp, h1, h2, rfl⟩⟩

theorem Moves.trans {n : Nat} {lo hi : Nat} {as bs cs : Vector α n} (h1 : Moves lo hi as bs)
    (h2 : Moves lo hi bs cs) : Moves lo hi as cs :=
  ⟨h2.perm.trans h1.perm, fun p hp h => (h2.out p hp h).trans (h1.out p hp h),
   fun p hp a b => by
     obtain ⟨p', hp', a1, a2, e1⟩ := h2.src p hp a b
     obtain ⟨p'', hp'', b1, b2, e2⟩ := h1.src p' hp' a1 a2
     exact ⟨p'', hp'', b1, b2, e1.trans e2⟩⟩

theorem Moves.widen {n : Nat} {lo hi lo' hi' : Nat} {as r : Vector α n} (h : Moves lo hi as r)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : Moves lo' hi' as r :=
  ⟨h.perm, fun p hp hout => h.out p hp (by omega), fun p hp a b => by
    by_cases hin : lo ≤ p ∧ p ≤ hi
    · obtain ⟨p', hp', a1, a2, e⟩ := h.src p hp hin.1 hin.2
      exact ⟨p', hp', by omega, by omega, e⟩
    · exact ⟨p, hp, a, b, h.out p hp (by omega)⟩⟩

theorem Moves.swap {n : Nat} {lo hi : Nat} (as : Vector α n) {i j : Nat} (hi' : i < n)
    (hj : j < n) (h1 : lo ≤ i) (h2 : i ≤ hi) (h3 : lo ≤ j) (h4 : j ≤ hi) :
    Moves lo hi as (as.swap i j hi' hj) := by
  refine ⟨?_, fun p hp hout => ?_, fun p hp a b => ?_⟩
  · rw [Vector.toArray_swap]
    exact Array.swap_perm _ _
  · rw [swap_get, if_neg (by omega), if_neg (by omega)]
  · rw [swap_get]
    split
    · exact ⟨j, hj, h3, h4, rfl⟩
    · split
      · exact ⟨i, hi', h1, h2, rfl⟩
      · exact ⟨p, hp, a, b, rfl⟩

/-- A swap that may or may not happen, as `qpartition` writes it. -/
def cswap (c : Bool) {n : Nat} (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) :
    Vector α n :=
  if c then as.swap i j hi hj else as

theorem Moves.cswap {n : Nat} {lo hi : Nat} (c : Bool) (as : Vector α n) {i j : Nat}
    (hi' : i < n) (hj : j < n) (h1 : lo ≤ i) (h2 : i ≤ hi) (h3 : lo ≤ j) (h4 : j ≤ hi) :
    Moves lo hi as (PCLink.cswap c as i j hi' hj) := by
  unfold PCLink.cswap
  split
  · exact Moves.swap as hi' hj h1 h2 h3 h4
  · exact Moves.refl lo hi as

/-! ## The partition loop -/

theorem loop_spec (key : α → Nat) {n : Nat} (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (j : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = j → as[hi] = pivot →
      (∀ p (hp : p < n), lo ≤ p → p < i → key as[p] < key pivot) →
      (∀ p (hp : p < n), i ≤ p → p < k → ¬ key as[p] < key pivot) →
      ∀ r, qsLoop (ltK key) lo hi hhi pivot as i k ilo ik w = r →
      Moves lo hi as r.2 ∧
      (∀ (hm : r.1.1 < n), r.2[r.1.1] = pivot) ∧
      (∀ p (hp : p < n), lo ≤ p → p < r.1.1 → key r.2[p] < key pivot) ∧
      (∀ p (hp : p < n), r.1.1 < p → p ≤ hi → ¬ key r.2[p] < key pivot) ∧
      ((∃ p, ∃ hp : p < n, i ≤ p ∧ p < hi ∧ ¬ key as[p] < key pivot) → r.1.1 < hi) := by
  intro j
  induction j with
  | zero =>
    intro as i k ilo ik w hj hpiv hlt hge r hr
    have hk : ¬ k < hi := by omega
    rw [qsLoop_eq, dif_neg hk] at hr
    subst hr
    have hin : i < n := by omega
    refine ⟨Moves.swap as hin hhi ilo (by omega) (by omega) (Nat.le_refl _), fun hm => ?_,
      fun p hp h1 h2 => ?_, fun p hp h1 h2 => ?_, fun ⟨p, hp, h1, h2, _⟩ => ?_⟩
    · show (as.swap i hi hin hhi)[i] = pivot
      rw [swap_get, if_pos rfl, hpiv]
    · show key (as.swap i hi hin hhi)[p] < key pivot
      have h2' : p < i := h2
      rw [swap_get, if_neg (by omega), if_neg (by omega)]
      exact hlt p hp h1 h2'
    · show ¬ key (as.swap i hi hin hhi)[p] < key pivot
      have h1' : i < p := h1
      rw [swap_get, if_neg (by omega)]
      by_cases hph : p = hi
      · rw [if_pos hph]
        exact hge i hin (Nat.le_refl _) (by omega)
      · rw [if_neg hph]
        exact hge p hp (by omega) (by omega)
    · show i < hi
      omega
  | succ j ih =>
    intro as i k ilo ik w hj hpiv hlt hge r hr
    have hk : k < hi := by omega
    have hkn : k < n := by omega
    have hin : i < n := by omega
    rw [qsLoop_eq, dif_pos hk] at hr
    split at hr
    · rename_i hc
      have hck : key as[k] < key pivot := (ltK_iff key _ _).1 hc
      have hpiv' : (as.swap i k hin hkn)[hi] = pivot := by
        rw [swap_get, if_neg (by omega), if_neg (by omega)]
        exact hpiv
      have hlt' : ∀ p (hp : p < n), lo ≤ p → p < i + 1 →
          key (as.swap i k hin hkn)[p] < key pivot := by
        intro p hp h1 h2
        rw [swap_get]
        by_cases hpi : p = i
        · rw [if_pos hpi]
          exact hck
        · rw [if_neg hpi, if_neg (by omega)]
          exact hlt p hp h1 (by omega)
      have hge' : ∀ p (hp : p < n), i + 1 ≤ p → p < k + 1 →
          ¬ key (as.swap i k hin hkn)[p] < key pivot := by
        intro p hp h1 h2
        rw [swap_get, if_neg (by omega)]
        by_cases hpk : p = k
        · rw [if_pos hpk]
          exact hge i hin (Nat.le_refl _) (by omega)
        · rw [if_neg hpk]
          exact hge p hp (by omega) (by omega)
      obtain ⟨hmv, hm1, hm2, hm3, hm4⟩ := ih (as.swap i k hin hkn) (i + 1) (k + 1) (by omega)
        (by omega) (by omega) (by omega) hpiv' hlt' hge' r hr
      refine ⟨(Moves.swap as hin hkn ilo (by omega) (by omega) (by omega)).trans hmv, hm1, hm2,
        hm3, fun ⟨p, hp, h1, h2, h3⟩ => hm4 ?_⟩
      have hpk : p ≠ k := by
        intro e
        subst e
        exact h3 hck
      by_cases hpi : p = i
      · subst hpi
        refine ⟨k, hkn, by omega, hk, ?_⟩
        rw [swap_get, if_neg (Ne.symm hpk), if_pos rfl]
        exact h3
      · refine ⟨p, hp, by omega, h2, ?_⟩
        rw [swap_get, if_neg hpi, if_neg hpk]
        exact h3
    · rename_i hc
      have hck : ¬ key as[k] < key pivot := fun h => hc ((ltK_iff key _ _).2 h)
      have hge' : ∀ p (hp : p < n), i ≤ p → p < k + 1 → ¬ key as[p] < key pivot := by
        intro p hp h1 h2
        by_cases hpk : p = k
        · subst hpk
          exact hck
        · exact hge p hp h1 (by omega)
      exact ih as i (k + 1) ilo (by omega) (by omega) (by omega) hpiv hlt hge' r hr

/-! ## The partition -/

/-- The first three steps of `qpartition`: put the median of the entries at lo, mid, hi at hi. -/
def stage3 (lt : α → α → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : Vector α n :=
  have hmid : (lo + hi) / 2 < n := by have := w; omega
  let as1 := PCLink.cswap (lt as[(lo + hi) / 2] as[lo]) as lo ((lo + hi) / 2) hlo hmid
  let as2 := PCLink.cswap (lt as1[hi] as1[lo]) as1 lo hi hlo hhi
  PCLink.cswap (lt as2[(lo + hi) / 2] as2[hi]) as2 ((lo + hi) / 2) hi hmid hhi

theorem qpartition_eq (lt : α → α → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Array.qpartition as lt lo hi w hlo hhi =
      qsLoop lt lo hi hhi (stage3 lt as lo hi w hlo hhi)[hi] (stage3 lt as lo hi w hlo hhi) lo lo
        (Nat.le_refl _) (Nat.le_refl _) w := rfl

theorem stage3_moves (lt : α → α → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Moves lo hi as (stage3 lt as lo hi w hlo hhi) := by
  unfold stage3
  exact ((Moves.cswap _ _ _ _ (Nat.le_refl _) (by omega) (by omega) (by omega)).trans
    (Moves.cswap _ _ _ _ (Nat.le_refl _) (by omega) w (Nat.le_refl _))).trans
    (Moves.cswap _ _ _ _ (by omega) (by omega) w (Nat.le_refl _))

/-- The last conditional swap leaves the entry at m not smaller than the one at hi. -/
theorem cswap_mid (key : α → Nat) {n : Nat} (as2 : Vector α n) (m hi : Nat) (hm : m < n)
    (hhi : hi < n) (hne : m ≠ hi) :
    ¬ key (PCLink.cswap (ltK key as2[m] as2[hi]) as2 m hi hm hhi)[m] <
      key (PCLink.cswap (ltK key as2[m] as2[hi]) as2 m hi hm hhi)[hi] := by
  unfold PCLink.cswap
  split
  · rename_i hc
    have := (ltK_iff key _ _).1 hc
    rw [swap_get, swap_get, if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
    omega
  · rename_i hc
    intro h
    exact hc ((ltK_iff key _ _).2 h)

/-- After the median-of-three swaps, the entry at mid is not smaller than the pivot at hi. -/
theorem stage3_mid (key : α → Nat) {n : Nat} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) (hlh : lo < hi) (hmid : (lo + hi) / 2 < n) :
    ¬ key (stage3 (ltK key) as lo hi w hlo hhi)[(lo + hi) / 2] <
      key (stage3 (ltK key) as lo hi w hlo hhi)[hi] :=
  cswap_mid key _ _ _ _ hhi (by omega)

/-- **Partition.** `qpartition` returns m and a rearrangement of [lo, hi] with the pivot at m,
smaller keys before it and no smaller keys after it; when lo < hi, m < hi. -/
theorem qpartition_spec (key : α → Nat) {n : Nat} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    ∀ r, Array.qpartition as (ltK key) lo hi w hlo hhi = r →
      Moves lo hi as r.2 ∧ ∃ hm : r.1.1 < n,
        (∀ p (hp : p < n), lo ≤ p → p < r.1.1 → key r.2[p] < key r.2[r.1.1]) ∧
        (∀ p (hp : p < n), r.1.1 < p → p ≤ hi → ¬ key r.2[p] < key r.2[r.1.1]) ∧
        (lo < hi → r.1.1 < hi) := by
  intro r hr
  rw [qpartition_eq] at hr
  have hmid : (lo + hi) / 2 < n := by omega
  obtain ⟨hmv, hm1, hm2, hm3, hm4⟩ := loop_spec key lo hi hhi _ (hi - lo)
    (stage3 (ltK key) as lo hi w hlo hhi) lo lo (Nat.le_refl _) (Nat.le_refl _) w rfl rfl
    (fun p hp h1 h2 => by omega) (fun p hp h1 h2 => by omega) r hr
  have hmn : r.1.1 < n := by have := r.1.2; omega
  refine ⟨(stage3_moves _ as lo hi w hlo hhi).trans hmv, hmn, fun p hp h1 h2 => ?_,
    fun p hp h1 h2 => ?_, fun hlh => hm4 ⟨(lo + hi) / 2, hmid, by omega, by omega,
      stage3_mid key as lo hi w hlo hhi hlh hmid⟩⟩
  · rw [hm1 hmn]
    exact hm2 p hp h1 h2
  · rw [hm1 hmn]
    exact hm3 p hp h1 h2

/-! ## The sort -/

theorem sort_spec (key : α → Nat) {n : Nat} :
    ∀ (j : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo < j →
      Moves lo hi as (qsSort (ltK key) as lo hi w hlo hhi) ∧
      ∀ p q (hp : p < n) (hq : q < n), lo ≤ p → p ≤ q → q ≤ hi →
        key (qsSort (ltK key) as lo hi w hlo hhi)[p] ≤
          key (qsSort (ltK key) as lo hi w hlo hhi)[q] := by
  intro j
  induction j with
  | zero => intro as lo hi w hlo hhi hj; omega
  | succ j ih =>
    intro as lo hi w hlo hhi hj
    rw [qsSort_eq]
    split
    · rename_i hlh
      split
      rename_i mid hmid as1 hq
      obtain ⟨hmv1', hmn, hpl', hpr', hph'⟩ := qpartition_spec key as lo hi w hlo hhi _ hq
      have hmv1 : Moves lo hi as as1 := hmv1'
      have hpl : ∀ p (hp : p < n), lo ≤ p → p < mid → key as1[p] < key as1[mid] := hpl'
      have hpr : ∀ p (hp : p < n), mid < p → p ≤ hi → ¬ key as1[p] < key as1[mid] := hpr'
      have hmhi : mid < hi := hph' hlh
      rw [dif_neg (by omega)]
      obtain ⟨hmv2, hs2⟩ := ih as1 lo mid hmid.1 hlo (by omega) (by omega)
      obtain ⟨hmv3, hs3⟩ := ih (qsSort (ltK key) as1 lo mid hmid.1 hlo (by omega)) (mid + 1) hi
        (by omega) (by omega) hhi (by omega)
      refine ⟨(hmv1.trans (hmv2.widen (Nat.le_refl _) (by omega))).trans
        (hmv3.widen (by omega) (Nat.le_refl _)), fun p q hp hq h1 h2 h3 => ?_⟩
      by_cases hqm : q ≤ mid
      · -- both in the first part: the second sort left them alone
        rw [hmv3.out p hp (Or.inl (by omega)), hmv3.out q hq (Or.inl (by omega))]
        exact hs2 p q hp hq h1 h2 hqm
      · by_cases hpm : mid + 1 ≤ p
        · exact hs3 p q hp hq hpm h2 h3
        · -- p in the first part, q in the second: p's key ≤ the pivot's ≤ q's key
          have hpiv : key (qsSort (ltK key) as1 lo mid hmid.1 hlo (by omega))[p] ≤ key as1[mid] := by
            obtain ⟨p', hp', a1, a2, e⟩ := hmv2.src p hp h1 (by omega)
            rw [e]
            by_cases hp'm : p' = mid
            · subst hp'm
              exact Nat.le_refl _
            · exact Nat.le_of_lt (hpl p' hp' a1 (by omega))
          have hq' : key as1[mid] ≤ key (qsSort (ltK key)
              (qsSort (ltK key) as1 lo mid hmid.1 hlo (by omega)) (mid + 1) hi (by omega)
              (by omega) hhi)[q] := by
            obtain ⟨q', hq'', a1, a2, e⟩ := hmv3.src q hq (by omega) h3
            rw [e, hmv2.out q' hq'' (Or.inr (by omega))]
            exact Nat.le_of_not_lt (hpr q' hq'' (by omega) a2)
          rw [hmv3.out p hp (Or.inl (by omega))]
          exact Nat.le_trans hpiv hq'
    · rename_i hlh
      have hlh' : lo = hi := by omega
      refine ⟨Moves.refl lo hi as, fun p q hp hq h1 h2 h3 => ?_⟩
      have : p = q := by omega
      subst this
      exact Nat.le_refl _

/-- **`qsort` permutes.** -/
theorem qsort_perm (key : α → Nat) (as : Array α) : (as.qsort (ltK key)).Perm as := by
  unfold Array.qsort
  split
  · exact Array.Perm.refl _
  · rename_i h
    exact (sort_spec key (as.size + 1) as.toVector _ _ (by omega) (by omega) (by omega)
      (by omega)).1.perm

/-- **`qsort` sorts by the key.** -/
theorem qsort_sorted (key : α → Nat) (as : Array α) :
    ∀ p q (hp : p < (as.qsort (ltK key)).size) (hq : q < (as.qsort (ltK key)).size), p ≤ q →
      key (as.qsort (ltK key))[p] ≤ key (as.qsort (ltK key))[q] := by
  unfold Array.qsort
  split
  · intro p q hp hq _
    exact absurd hq (by simp_all)
  · rename_i h
    intro p q hp hq hpq
    have hs := (sort_spec key (as.size + 1) as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega)
      (by omega) (by omega)).2
    simp only [Vector.size_toArray] at hp hq
    exact hs p q hp hq (by omega) hpq (by omega)

end QSort

end PCLink
