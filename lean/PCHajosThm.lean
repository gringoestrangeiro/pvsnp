import PCHajosBudget

/-!
# Hajós' theorem, and the Hajós road's one step

**The fold step (`fold_step`).** Let x be adjacent to neither y₁ nor y₂, where y₁–y₂ is an edge.
Then G is exactly the fold of G + xy₁ and G + xy₂: their join along the added edges, with the
copies identified. If both are tight at degree d, G is tight at degree d + 1. Write
A = y_x − y_y₁, B = y_x − y_y₂, and P for the difference of any edge of G. The two graphs give
the pairs A·P and B·P at degree d + 1 (`PCHajosBudget.pair_of_tightU`). Because
E(y₁,y₂) = (B − A)² − 1 = A² + AB + B² − 1, we get P = A·(AP) + B·(AP) + B·(BP) − P·E. For the
edge y₁–y₂ itself, P = B − A, so P² = BP − AP.

**Hajós' theorem as a recursion (`hajos_rec`).** Every loop-free graph on [0, n) with no
3-coloring is reached by fold steps from graphs with four pairwise adjacent vertices. The
induction runs on the number of non-adjacent pairs (`nonAdj`).
* If some x is adjacent to neither end of an edge y₁–y₂, both G + xy₁ and G + xy₂ have fewer
  non-adjacent pairs, so they are covered by induction.
* Otherwise, "equal or not adjacent" is an equivalence relation. Its classes are the first
  vertices of each class (`k4_or_col`): four of them are pairwise adjacent, or there are at
  most three and coloring by class is a 3-coloring.

**What follows.**
* `rec_tight`, `refuted_some_degree`: every graph with no 3-coloring is tight at degree
  3 + (its fold depth), so the program answers "no coloring" at some degree. The loop is
  complete, and this is unconditional -- no open hypothesis anywhere in this chain.
-/

namespace PCHajosThm

open PCTight PCMerge PCJoin PCMergeCherry PCHajosBudget

/-! ## Small facts -/

theorem adj_symm {es : Edges} {a b : Nat} (h : Adj es a b) : Adj es b a := h.symm

theorem adj_cons {es : Edges} {g : Nat × Nat} {a b : Nat} (h : Adj es a b) : Adj (g :: es) a b :=
  h.elim (fun h => Or.inl (List.mem_cons.2 (Or.inr h)))
    (fun h => Or.inr (List.mem_cons.2 (Or.inr h)))

/-- From the constant 1, degree d (d ≥ 1) derives y_a − y_b. -/
theorem lin_of_one {d : Nat} {S : List Expr} (hd : 1 ≤ d) (a b : Nat)
    (h : Derives d S (.const 1)) : Derives d S (Lin a b) := by
  have hl : (Expr.const 1).deg < d := by show 0 < d; omega
  refine (Derives.lin 1 2 (Derives.mulv a h hl) (Derives.mulv b h hl)).congr (fun σ => ?_)
    (by rw [deg_Lin]; omega)
  simp only [Lin, Expr.eval]
  generalize σ a = A
  generalize σ b = B
  revert A B
  decide

/-! ## Tightness under renaming and under adding edges -/

/-- Renaming by a map that is one-to-one on the vertices keeps tightness. -/
theorem tight_rename_inj {d : Nat} {es : Edges} {m : Nat} (t : TightU d es) (ρ : Nat → Nat)
    (hvert : ∀ g ∈ es, g.1 < m ∧ g.2 < m) (hinj : ∀ u v, u < m → v < m → ρ u = ρ v → u = v) :
    TightU d (es.map (emap ρ)) := by
  intro f' hf'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf'
  refine ((t e he).rename ρ).mono fun q hq => ?_
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs_rename hq
  obtain ⟨hgm, hgne⟩ := mem_delU.1 hg
  refine mem_edgeEqs.2 ⟨emap ρ g, mem_delU.2 ⟨List.mem_map.2 ⟨g, hgm, rfl⟩, fun hs => hgne ?_⟩, rfl⟩
  have vg := hvert g hgm
  have ve := hvert e he
  rcases hs with h | h
  · have h1 : ρ g.1 = ρ e.1 := congrArg Prod.fst h
    have h2 : ρ g.2 = ρ e.2 := congrArg Prod.snd h
    exact Or.inl (Prod.ext (hinj _ _ vg.1 ve.1 h1) (hinj _ _ vg.2 ve.2 h2))
  · have h1 : ρ g.1 = ρ e.2 := congrArg Prod.fst h
    have h2 : ρ g.2 = ρ e.1 := congrArg Prod.snd h
    exact Or.inr (Prod.ext (hinj _ _ vg.1 ve.2 h1) (hinj _ _ vg.2 ve.1 h2))

/-- `Same (g.2, g.1) e` is `Same g e`. -/
theorem same_of_swap {g e : Nat × Nat} (h : Same (g.2, g.1) e) : Same g e := by
  rcases h with h | h
  · exact Or.inr (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  · exact Or.inl (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

/-- **Adding edges keeps tightness.** If every edge of `es'` is an edge of `es`, `es'` is tight
at degree d and has an edge, then `es` is tight at degree d. -/
theorem tight_superset {d : Nat} (hd : 2 ≤ d) {es es' : Edges} (t : TightU d es')
    (hsub : ∀ g ∈ es', Adj es g.1 g.2) {g0 : Nat × Nat} (hg0 : g0 ∈ es') : TightU d es := by
  intro f hf
  by_cases hfs : ∃ e ∈ es', Same f e
  · obtain ⟨e, he, hfe⟩ := hfs
    have hL : Derives d (edgeEqs (delU es f)) (Lin e.1 e.2) := by
      refine (t e he).cut fun q hq => ?_
      obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq
      obtain ⟨hgm, hgne⟩ := mem_delU.1 hg
      refine ax_edge' hd ?_
      rcases hsub g hgm with h | h
      · exact Or.inl (mem_delU.2 ⟨h, fun hs => hgne (same_trans hs hfe)⟩)
      · exact Or.inr (mem_delU.2 ⟨h, fun hs => hgne (same_of_swap (same_trans hs hfe))⟩)
    rcases hfe with rfl | rfl
    · exact hL
    · exact lin_flip (by omega) hL
  · have hr : Derives d (edgeEqs (delU es f)) (.const 1) := by
      refine (refuted_of_tightU hd t hg0).cut fun q hq => ?_
      obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq
      refine ax_edge' hd ?_
      have hnf : ¬ Same f g := fun h => hfs ⟨g, hg, h⟩
      rcases hsub g hg with h | h
      · exact Or.inl (mem_delU.2 ⟨h, fun hs => hnf (same_comm hs)⟩)
      · exact Or.inr (mem_delU.2 ⟨h, fun hs => hnf (same_comm (same_of_swap hs))⟩)
    exact lin_of_one (by omega) f.1 f.2 hr

/-! ## The base: four pairwise adjacent vertices -/

/-- Four pairwise adjacent vertices. -/
def HasK4 (es : Edges) : Prop :=
  ∃ a b c d : Nat, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Adj es a b ∧ Adj es a c ∧ Adj es a d ∧ Adj es b c ∧ Adj es b d ∧ Adj es c d

/-- 0 ↦ a, 1 ↦ b, 2 ↦ c, 3 ↦ d. -/
def k4map (a b c d : Nat) (x : Nat) : Nat :=
  if x = 0 then a else if x = 1 then b else if x = 2 then c else d

/-- **A graph with four pairwise adjacent vertices is tight at degree 3.** -/
theorem base_tight {es : Edges} (h : HasK4 es) : TightU 3 es := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4, h5, h6⟩ := h
  have k0 : k4map a b c d 0 = a := rfl
  have k1 : k4map a b c d 1 = b := rfl
  have k2 : k4map a b c d 2 = c := rfl
  have k3 : k4map a b c d 3 = d := rfl
  have hinj : ∀ u v, u < 4 → v < 4 → k4map a b c d u = k4map a b c d v → u = v := by
    intro u v hu hv huv
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [k0, k1, k2, k3] at huv <;> omega
  have t := tight_rename_inj (m := 4) k4_tightU (k4map a b c d) (by decide) hinj
  have hmap : k4.map (emap (k4map a b c d)) = [(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)] :=
    rfl
  rw [hmap] at t
  refine tight_superset (by decide) t ?_ (List.mem_cons.2 (Or.inl rfl))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-! ## Counting non-adjacent pairs -/

theorem countP_le' {α : Type} {l : List α} {p q : α → Bool}
    (hle : ∀ a ∈ l, q a = true → p a = true) : l.countP q ≤ l.countP p := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons b l ih =>
    rw [List.countP_cons, List.countP_cons]
    have h := ih fun a ha => hle a (List.mem_cons.2 (Or.inr ha))
    have hb := hle b (List.mem_cons.2 (Or.inl rfl))
    by_cases hq : q b = true
    · rw [if_pos hq, if_pos (hb hq)]; omega
    · rw [if_neg hq]
      by_cases hp : p b = true
      · rw [if_pos hp]; omega
      · rw [if_neg hp]; omega

theorem countP_lt' {α : Type} {l : List α} {p q : α → Bool}
    (hle : ∀ a ∈ l, q a = true → p a = true) (hex : ∃ a ∈ l, p a = true ∧ q a = false) :
    l.countP q < l.countP p := by
  induction l with
  | nil =>
    obtain ⟨a, ha, -⟩ := hex
    cases ha
  | cons b l ih =>
    rw [List.countP_cons, List.countP_cons]
    have hle' : ∀ a ∈ l, q a = true → p a = true :=
      fun a ha => hle a (List.mem_cons.2 (Or.inr ha))
    have hb := hle b (List.mem_cons.2 (Or.inl rfl))
    have hmono := countP_le' hle'
    obtain ⟨a, ha, hpa, hqa⟩ := hex
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [if_pos hpa, if_neg (by simp [hqa])]; omega
    · have hlt := ih hle' ⟨a, ha, hpa, hqa⟩
      by_cases hq : q b = true
      · rw [if_pos hq, if_pos (hb hq)]; omega
      · rw [if_neg hq]
        by_cases hp : p b = true
        · rw [if_pos hp]; omega
        · rw [if_neg hp]; omega

/-- The number of ordered pairs below n that are not adjacent. -/
def nonAdj (n : Nat) (es : Edges) : Nat :=
  (List.range (n * n)).countP fun k => !decide (Adj es (k / n) (k % n))

/-- Adding an edge between two non-adjacent vertices below n lowers the count. -/
theorem nonAdj_lt {n : Nat} {es : Edges} {x y : Nat} (hx : x < n) (hy : y < n)
    (hxy : ¬ Adj es x y) : nonAdj n ((x, y) :: es) < nonAdj n es := by
  unfold nonAdj
  have hn : 0 < n := by omega
  apply countP_lt'
  · intro k _ hk
    have hk' : ¬ Adj ((x, y) :: es) (k / n) (k % n) := by
      intro h
      rw [decide_eq_true h] at hk
      exact absurd hk (by decide)
    have hk'' : ¬ Adj es (k / n) (k % n) := fun h => hk' (adj_cons h)
    rw [decide_eq_false hk'']
    rfl
  · have hdiv : (x * n + y) / n = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hy, Nat.zero_add]
    have hmod : (x * n + y) % n = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    have hlt : x * n + y < n * n := by
      have h1 : (x + 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hx)
      rw [Nat.succ_mul] at h1
      omega
    refine ⟨x * n + y, List.mem_range.2 hlt, ?_, ?_⟩
    · show (!decide (Adj es ((x * n + y) / n) ((x * n + y) % n))) = true
      rw [hdiv, hmod, decide_eq_false hxy]
      rfl
    · show (!decide (Adj ((x, y) :: es) ((x * n + y) / n) ((x * n + y) % n))) = false
      have hA : Adj ((x, y) :: es) x y := Or.inl (List.mem_cons.2 (Or.inl rfl))
      rw [hdiv, hmod, decide_eq_true hA]
      rfl

/-! ## Colorings -/

/-- A 3-coloring of an edge list (the same as `PCCert.Colorable` for the graph). -/
def Col (es : Edges) : Prop := ∃ y : Nat → Nat, (∀ v, y v < 3) ∧ ∀ e ∈ es, y e.1 ≠ y e.2

theorem not_col_cons {es : Edges} (g : Nat × Nat) (h : ¬ Col es) : ¬ Col (g :: es) :=
  fun ⟨y, hy, hc⟩ => h ⟨y, hy, fun e he => hc e (List.mem_cons.2 (Or.inr he))⟩

theorem edge_of_not_col {es : Edges} (h : ¬ Col es) : ∃ g, g ∈ es := by
  cases es with
  | nil => exact absurd ⟨fun _ => 0, fun _ => (by decide : (0 : Nat) < 3), fun e he => by cases he⟩ h
  | cons g _ => exact ⟨g, List.mem_cons.2 (Or.inl rfl)⟩

/-- Same class: equal, or not adjacent. -/
def SameCls (es : Edges) (u v : Nat) : Prop := u = v ∨ ¬ Adj es u v

instance (es : Edges) (u v : Nat) : Decidable (SameCls es u v) :=
  inferInstanceAs (Decidable (u = v ∨ ¬ Adj es u v))

theorem four_of_length {L : List Nat} (h : 4 ≤ L.length) :
    ∃ a b c d rest, L = a :: b :: c :: d :: rest := by
  match L, h with
  | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩
  | [], h => exact absurd h (by simp)
  | [_], h => exact absurd h (by simp)
  | [_, _], h => exact absurd h (by simp)
  | [_, _, _], h => exact absurd h (by simp)

/-- **Four pairwise adjacent vertices, or a 3-coloring.** If no vertex below n is adjacent to
neither end of an edge y₁–y₂ (and different from both), then "equal or not adjacent" is an
equivalence relation. Take the first vertex of each class: four of them are pairwise adjacent,
or coloring by class is a 3-coloring. -/
theorem k4_or_col {n : Nat} {es : Edges} (hloop : ∀ g ∈ es, g.1 ≠ g.2)
    (hvert : ∀ g ∈ es, g.1 < n ∧ g.2 < n)
    (htr : ∀ x y₁ y₂, x < n → y₁ < n → y₂ < n → x ≠ y₁ → x ≠ y₂ →
      ¬ Adj es x y₁ → ¬ Adj es x y₂ → ¬ Adj es y₁ y₂) :
    HasK4 es ∨ Col es := by
  have symm : ∀ u v, SameCls es u v → SameCls es v u := by
    intro u v h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr fun h' => h (adj_symm h')
  have trans : ∀ u v w, u < n → v < n → w < n → SameCls es u v → SameCls es v w →
      SameCls es u w := by
    intro u v w hu hv hw h1 h2
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    by_cases huw : u = w
    · exact Or.inl huw
    by_cases hvu : v = u
    · subst hvu
      exact Or.inr h2
    by_cases hvw : v = w
    · subst hvw
      exact Or.inr h1
    exact Or.inr (htr v u w hv hu hw hvu hvw (fun h => h1 (adj_symm h)) h2)
  -- the first vertex of each class
  obtain ⟨F, hF⟩ : ∃ F : List Nat,
      F = (List.range n).filter fun v => decide (∀ u, u < v → Adj es u v) := ⟨_, rfl⟩
  have hFmem : ∀ v, v ∈ F ↔ v < n ∧ ∀ u, u < v → Adj es u v := by
    intro v
    simp only [hF, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hFsort : F.Pairwise (· < ·) := by
    rw [hF]
    exact List.pairwise_lt_range.filter _
  have hFadj : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Adj es u v := by
    intro u hu v hv huv
    rcases Nat.lt_or_gt_of_ne huv with h | h
    · exact ((hFmem v).1 hv).2 u h
    · exact adj_symm (((hFmem u).1 hu).2 v h)
  -- every vertex below n has the first vertex of its class in F
  have hrep : ∀ m v, v ≤ m → v < n → ∃ u ∈ F, SameCls es u v := by
    intro m
    induction m with
    | zero =>
      intro v hv hvn
      have hv0 : v = 0 := by omega
      subst hv0
      exact ⟨0, (hFmem 0).2 ⟨hvn, fun u hu => absurd hu (Nat.not_lt_zero u)⟩, Or.inl rfl⟩
    | succ m ih =>
      intro v hv hvn
      by_cases hall : ∀ u, u < v → Adj es u v
      · exact ⟨v, (hFmem v).2 ⟨hvn, hall⟩, Or.inl rfl⟩
      · obtain ⟨u, hu, hna⟩ : ∃ u, u < v ∧ ¬ Adj es u v :=
          Classical.byContradiction fun hne => hall fun u hu =>
            Classical.byContradiction fun hna => hne ⟨u, hu, hna⟩
        obtain ⟨w, hw, hwu⟩ := ih u (by omega) (by omega)
        exact ⟨w, hw, trans w u v ((hFmem w).1 hw).1 (by omega) hvn hwu (Or.inr hna)⟩
  by_cases hlen : 4 ≤ F.length
  · -- four first vertices: pairwise adjacent
    left
    obtain ⟨a, b, c, d, rest, hFe⟩ := four_of_length hlen
    have mem : ∀ z, z ∈ a :: b :: c :: d :: rest → z ∈ F := fun z hz => hFe ▸ hz
    rw [hFe] at hFsort
    simp only [List.pairwise_cons] at hFsort
    obtain ⟨ha, hb, hc, -⟩ := hFsort
    have hab : a < b := ha b (by simp)
    have hac : a < c := ha c (by simp)
    have had : a < d := ha d (by simp)
    have hbc : b < c := hb c (by simp)
    have hbd : b < d := hb d (by simp)
    have hcd : c < d := hc d (by simp)
    have ma := mem a (by simp)
    have mb := mem b (by simp)
    have mc := mem c (by simp)
    have md := mem d (by simp)
    exact ⟨a, b, c, d, by omega, by omega, by omega, by omega, by omega, by omega,
      hFadj a ma b mb (by omega), hFadj a ma c mc (by omega), hFadj a ma d md (by omega),
      hFadj b mb c mc (by omega), hFadj b mb d md (by omega), hFadj c mc d md (by omega)⟩
  · -- at most three classes: color by class
    right
    have hlt3 : F.length ≤ 3 := by omega
    refine ⟨fun v => (F.findIdx fun u => decide (SameCls es u v)) % 3,
      fun v => Nat.mod_lt _ (by decide), ?_⟩
    intro e he
    have hv := hvert e he
    have hne : e.1 ≠ e.2 := hloop e he
    have hadj : Adj es e.1 e.2 := Or.inl he
    obtain ⟨u₁, hu₁, hs₁⟩ := hrep e.1 e.1 (Nat.le_refl _) hv.1
    obtain ⟨u₂, hu₂, hs₂⟩ := hrep e.2 e.2 (Nat.le_refl _) hv.2
    have hi₁ : (F.findIdx fun u => decide (SameCls es u e.1)) < F.length :=
      List.findIdx_lt_length_of_exists ⟨u₁, hu₁, decide_eq_true hs₁⟩
    have hi₂ : (F.findIdx fun u => decide (SameCls es u e.2)) < F.length :=
      List.findIdx_lt_length_of_exists ⟨u₂, hu₂, decide_eq_true hs₂⟩
    have g₁ : SameCls es (F[F.findIdx fun u => decide (SameCls es u e.1)]'hi₁) e.1 :=
      of_decide_eq_true (List.findIdx_getElem (w := hi₁))
    have g₂ : SameCls es (F[F.findIdx fun u => decide (SameCls es u e.2)]'hi₂) e.2 :=
      of_decide_eq_true (List.findIdx_getElem (w := hi₂))
    intro heq
    have h : (F.findIdx fun u => decide (SameCls es u e.1)) % 3 =
        (F.findIdx fun u => decide (SameCls es u e.2)) % 3 := heq
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi₁ hlt3),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi₂ hlt3)] at h
    have hel : ∀ (i j : Nat) (hi : i < F.length) (hj : j < F.length), i = j → F[i] = F[j] := by
      intro i j hi hj hij
      subst hij
      rfl
    rw [hel _ _ hi₁ hi₂ h] at g₁
    have hm : F[F.findIdx fun u => decide (SameCls es u e.2)]'hi₂ < n :=
      ((hFmem _).1 (List.getElem_mem hi₂)).1
    rcases trans e.1 _ e.2 hv.1 hm hv.2 (symm _ _ g₁) g₂ with h' | h'
    · exact hne h'
    · exact h' hadj

/-! ## Hajós' theorem as a recursion -/

/-- **Hajós' recursion.** The base has four pairwise adjacent vertices. A step takes x adjacent
to neither end of an edge y₁–y₂, with G + xy₁ and G + xy₂ both covered. k bounds the depth. -/
inductive HajosRec : Nat → Edges → Prop
  | base {es : Edges} : HasK4 es → HajosRec 0 es
  | step {k : Nat} {es : Edges} {x y₁ y₂ : Nat} :
      Adj es y₁ y₂ → x ≠ y₁ → x ≠ y₂ → ¬ Adj es x y₁ → ¬ Adj es x y₂ →
      HajosRec k ((x, y₁) :: es) → HajosRec k ((x, y₂) :: es) → HajosRec (k + 1) es
  | lift {k : Nat} {es : Edges} : HajosRec k es → HajosRec (k + 1) es

theorem rec_lift {k k' : Nat} {es : Edges} (h : HajosRec k es) (hk : k ≤ k') :
    HajosRec k' es := by
  induction hk with
  | refl => exact h
  | step _ ih => exact .lift ih

theorem k4_of_noWitness {n : Nat} {es : Edges} (hloop : ∀ g ∈ es, g.1 ≠ g.2)
    (hvert : ∀ g ∈ es, g.1 < n ∧ g.2 < n)
    (hw : ¬ ∃ x y₁ y₂, x < n ∧ y₁ < n ∧ y₂ < n ∧ x ≠ y₁ ∧ x ≠ y₂ ∧
      ¬ Adj es x y₁ ∧ ¬ Adj es x y₂ ∧ Adj es y₁ y₂)
    (hnc : ¬ Col es) : HasK4 es := by
  have htr : ∀ x y₁ y₂, x < n → y₁ < n → y₂ < n → x ≠ y₁ → x ≠ y₂ →
      ¬ Adj es x y₁ → ¬ Adj es x y₂ → ¬ Adj es y₁ y₂ :=
    fun x y₁ y₂ hx hy₁ hy₂ h₁ h₂ hn₁ hn₂ hy => hw ⟨x, y₁, y₂, hx, hy₁, hy₂, h₁, h₂, hn₁, hn₂, hy⟩
  rcases k4_or_col hloop hvert htr with h | h
  · exact h
  · exact absurd h hnc

theorem cons_loop {es : Edges} {x y : Nat} (hxy : x ≠ y) (hloop : ∀ g ∈ es, g.1 ≠ g.2) :
    ∀ g ∈ (x, y) :: es, g.1 ≠ g.2 := fun g hg => by
  rcases List.mem_cons.1 hg with rfl | hg
  · exact hxy
  · exact hloop g hg

theorem cons_vert {es : Edges} {n x y : Nat} (hx : x < n) (hy : y < n)
    (hvert : ∀ g ∈ es, g.1 < n ∧ g.2 < n) : ∀ g ∈ (x, y) :: es, g.1 < n ∧ g.2 < n :=
  fun g hg => by
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨hx, hy⟩
    · exact hvert g hg

theorem hajos_rec_aux {n : Nat} (m : Nat) : ∀ (es : Edges), nonAdj n es ≤ m →
    (∀ g ∈ es, g.1 ≠ g.2) → (∀ g ∈ es, g.1 < n ∧ g.2 < n) → ¬ Col es →
    ∃ k, HajosRec k es := by
  induction m with
  | zero =>
    intro es hm hloop hvert hnc
    rcases Classical.em (∃ x y₁ y₂, x < n ∧ y₁ < n ∧ y₂ < n ∧ x ≠ y₁ ∧ x ≠ y₂ ∧
        ¬ Adj es x y₁ ∧ ¬ Adj es x y₂ ∧ Adj es y₁ y₂) with hw | hw
    · obtain ⟨x, y₁, -, hx, hy₁, -, -, -, hn₁, -, -⟩ := hw
      have := nonAdj_lt hx hy₁ hn₁
      omega
    · exact ⟨0, .base (k4_of_noWitness hloop hvert hw hnc)⟩
  | succ m ih =>
    intro es hm hloop hvert hnc
    rcases Classical.em (∃ x y₁ y₂, x < n ∧ y₁ < n ∧ y₂ < n ∧ x ≠ y₁ ∧ x ≠ y₂ ∧
        ¬ Adj es x y₁ ∧ ¬ Adj es x y₂ ∧ Adj es y₁ y₂) with hw | hw
    · obtain ⟨x, y₁, y₂, hx, hy₁, hy₂, hx₁, hx₂, hn₁, hn₂, hy⟩ := hw
      obtain ⟨k₁, h₁⟩ := ih ((x, y₁) :: es) (by have := nonAdj_lt hx hy₁ hn₁; omega)
        (cons_loop hx₁ hloop) (cons_vert hx hy₁ hvert) (not_col_cons _ hnc)
      obtain ⟨k₂, h₂⟩ := ih ((x, y₂) :: es) (by have := nonAdj_lt hx hy₂ hn₂; omega)
        (cons_loop hx₂ hloop) (cons_vert hx hy₂ hvert) (not_col_cons _ hnc)
      exact ⟨max k₁ k₂ + 1, .step hy hx₁ hx₂ hn₁ hn₂ (rec_lift h₁ (Nat.le_max_left _ _))
        (rec_lift h₂ (Nat.le_max_right _ _))⟩
    · exact ⟨0, .base (k4_of_noWitness hloop hvert hw hnc)⟩

/-- **Hajós' theorem, as a recursion.** Every loop-free graph on [0, n) with no 3-coloring is
reached by fold steps from graphs with four pairwise adjacent vertices. -/
theorem hajos_rec {n : Nat} {es : Edges} (hloop : ∀ g ∈ es, g.1 ≠ g.2)
    (hvert : ∀ g ∈ es, g.1 < n ∧ g.2 < n) (hnc : ¬ Col es) : ∃ k, HajosRec k es :=
  hajos_rec_aux (nonAdj n es) es (Nat.le_refl _) hloop hvert hnc

/-! ## The fold step -/

/-- Removing the added edge gives back the graph. -/
theorem delU_added {es : Edges} {x y : Nat} (hn : ¬ Adj es x y) :
    delU ((x, y) :: es) (x, y) = es := by
  show List.filter _ ((x, y) :: es) = es
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
  intro g hg
  simp only [decide_eq_true_eq]
  rintro (rfl | rfl)
  · exact hn (Or.inl hg)
  · exact hn (Or.inr hg)

/-- **The fold step, one degree up.** If G + xy₁ and G + xy₂ are tight at degree d, G is tight
at degree d + 1. -/
theorem fold_step {d : Nat} (hd : 2 ≤ d) {es : Edges} {x y₁ y₂ : Nat}
    (hloop : ∀ g ∈ es, g.1 ≠ g.2) (hy : Adj es y₁ y₂) (hx₁ : x ≠ y₁) (hx₂ : x ≠ y₂)
    (hn₁ : ¬ Adj es x y₁) (hn₂ : ¬ Adj es x y₂)
    (t₁ : TightU d ((x, y₁) :: es)) (t₂ : TightU d ((x, y₂) :: es)) :
    TightU (d + 1) es := by
  intro f hf
  have P₁ := pair_of_tightU hd (cons_loop hx₁ hloop) t₁ (e := (x, y₁))
    (List.mem_cons.2 (Or.inl rfl)) (List.mem_cons.2 (Or.inr hf))
  have P₂ := pair_of_tightU hd (cons_loop hx₂ hloop) t₂ (e := (x, y₂))
    (List.mem_cons.2 (Or.inl rfl)) (List.mem_cons.2 (Or.inr hf))
  rw [delU_added hn₁] at P₁
  rw [delU_added hn₂] at P₂
  by_cases hs : Same f (y₁, y₂)
  · rcases hs with rfl | rfl
    · refine lin_of_sq y₁ y₂ (by omega) ((Derives.lin 2 1 P₁ P₂).congr (fun σ => ?_)
        (by show (Lin y₁ y₂).deg + (Lin y₁ y₂).deg ≤ d + 1; rw [deg_Lin]; omega))
      simp only [Lin, Expr.eval]
      generalize σ x = X
      generalize σ y₁ = A
      generalize σ y₂ = B
      revert X A B
      decide
    · refine lin_of_sq y₂ y₁ (by omega) ((Derives.lin 1 2 P₁ P₂).congr (fun σ => ?_)
        (by show (Lin y₂ y₁).deg + (Lin y₂ y₁).deg ≤ d + 1; rw [deg_Lin]; omega))
      simp only [Lin, Expr.eval]
      generalize σ x = X
      generalize σ y₁ = A
      generalize σ y₂ = B
      revert X A B
      decide
  · have hE : Derives (d + 1) (edgeEqs (delU es f)) (E y₁ y₂) := by
      refine ax_edge' (by omega) ?_
      rcases hy with h | h
      · exact Or.inl (mem_delU.2 ⟨h, fun h' => hs (same_comm h')⟩)
      · exact Or.inr (mem_delU.2 ⟨h, fun h' => hs (same_flip.1 (same_comm h'))⟩)
    have T1 := mulLin x y₁ P₁ (by simp only [Expr.deg, deg_Lin]; omega)
    have T2 := mulLin x y₂ P₁ (by simp only [Expr.deg, deg_Lin]; omega)
    have T3 := mulLin x y₂ P₂ (by simp only [Expr.deg, deg_Lin]; omega)
    have T4 := mulLin f.1 f.2 hE (by rw [deg_E]; omega)
    refine (Derives.lin 1 1 (Derives.lin 1 1 T1 T2) (Derives.lin 1 2 T3 T4)).congr
      (fun σ => ?_) (by rw [deg_Lin]; omega)
    simp only [Lin, E, Expr.eval]
    generalize σ x = X
    generalize σ y₁ = A
    generalize σ y₂ = B
    generalize σ f.1 = P
    generalize σ f.2 = Q
    revert X A B P Q
    decide

/-! ## What follows -/

/-- **Every graph reached by the recursion is tight at degree 3 + k.** -/
theorem rec_tight {k : Nat} {es : Edges} (h : HajosRec k es) :
    (∀ g ∈ es, g.1 ≠ g.2) → TightU (3 + k) es := by
  induction h with
  | base hk => exact fun _ => base_tight hk
  | @step k es x y₁ y₂ hy hx₁ hx₂ hn₁ hn₂ _ _ ih₁ ih₂ =>
    intro hloop
    exact fold_step (d := 3 + k) (by omega) hloop hy hx₁ hx₂ hn₁ hn₂
      (ih₁ (cons_loop hx₁ hloop)) (ih₂ (cons_loop hx₂ hloop))
  | lift _ ih => exact fun hloop => tightU_lift (ih hloop) (by omega)

/-- **The loop is complete.** For every loop-free graph with no 3-coloring, the program answers
"no coloring" at some degree (3 + the fold depth). -/
theorem refuted_some_degree (G : Integrator.Graph)
    (hloop : ∀ e ∈ G.edges.toList, e.1 ≠ e.2)
    (hvert : ∀ e ∈ G.edges.toList, e.1 < G.n ∧ e.2 < G.n) (hnc : ¬ PCCert.Colorable G) :
    ∃ k, PCCertSize.answerT G (3 + k) = true := by
  have hnc' : ¬ Col G.edges.toList := hnc
  obtain ⟨k, hk⟩ := hajos_rec hloop hvert hnc'
  obtain ⟨g, hg⟩ := edge_of_not_col hnc'
  exact ⟨k, PCLink.answerT_complete' G (3 + k) (by omega) hloop hvert
    (refuted_of_tightU (by omega) (rec_tight hk hloop) hg)⟩

end PCHajosThm
