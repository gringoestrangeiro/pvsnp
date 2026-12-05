import PCMerge

/-!
# Joins keep the cherry (proof, part two: joins)

`PCMerge.merge_tight4`: a merge keeps tightness at degree 4 wherever the cherry holds. For the
induction over Hajós' construction, the cherry itself has to survive every step. This file
does joins:

* `joinU_tight`: a Hajós join of two tight graphs is tight (edges unordered).
* `joinU_cherries`: if both graphs are tight and every cherry holds in both, every cherry holds
  in the join, at degree 4. A cherry here is any two different edges at a vertex, whether or
  not their far ends are adjacent.
* `k4_cherries`: every cherry of K4 holds at degree 3, hence at 4.

The cherries of a join, by where their two edges come from:
* both from one graph: that graph's cherry, with the join's deleted edge rebuilt by the bridge;
* at the glued vertex, one edge from each graph, with A = y_x − y_y₁, B = y_x − y_z,
  P = y_x − y_p, Q = y_x − y_q: P·Q = (BQ)(PB) + (AP)(BQ) + (AP)(QA) + 2·E(y₁,z)·PQ,
  each term a degree-2 line times a degree-2 multiplier: exactly degree 4;
* one edge the new edge y₁–z: the other graph's cherry plus the transported y_x = y_z.

**Not covered here:** merges keeping the cherry.
-/

namespace PCJoin

open PCTight PCMerge

/-! ## Unordered edges -/

/-- The same edge, either way round. -/
abbrev Same (g e : Nat × Nat) : Prop := g = e ∨ g = (e.2, e.1)

theorem same_comm {g e : Nat × Nat} (h : Same g e) : Same e g := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem same_trans {f g e : Nat × Nat} (h1 : Same f g) (h2 : Same g e) : Same f e := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem same_flip {g : Nat × Nat} {a b : Nat} : Same g (b, a) ↔ Same g (a, b) :=
  ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

theorem same_ends {g : Nat × Nat} {a b : Nat} (h : Same g (a, b)) :
    (g.1 = a ∧ g.2 = b) ∨ (g.1 = b ∧ g.2 = a) := by
  rcases h with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Below `off` versus reaching `off`: never the same edge. -/
theorem low_ne_high {g : Nat × Nat} {a b off : Nat} (hg : g.1 < off ∧ g.2 < off)
    (hab : off ≤ a ∨ off ≤ b) : ¬ Same g (a, b) := fun h => by
  rcases same_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem adj_of_same {es : Edges} {g : Nat × Nat} (hg : g ∈ es) {a b : Nat} (h : Same g (a, b)) :
    Adj es a b := adj_of hg h

theorem mem_delU2 {es : Edges} {e₁ e₂ g : Nat × Nat} :
    g ∈ delU (delU es e₁) e₂ ↔ g ∈ es ∧ ¬ Same g e₁ ∧ ¬ Same g e₂ := by
  rw [mem_delU, mem_delU, and_assoc]

/-! ## Small derivations -/

theorem E_swap {d : Nat} {S : List Expr} {a b : Nat} (hd : 2 ≤ d) (h : Derives d S (E a b)) :
    Derives d S (E b a) := by
  refine h.congr (fun σ => ?_) (by rw [deg_E]; exact hd)
  simp only [E, Lin, Expr.eval]
  generalize σ a = A
  generalize σ b = B
  revert A B
  decide

/-- A derived line times y_a − y_b. -/
theorem mulLin {d : Nat} {S : List Expr} {P : Expr} (a b : Nat) (h : Derives d S P)
    (hd : P.deg + 1 ≤ d) : Derives d S (.mul (Lin a b) P) := by
  have hl : P.deg < d := by omega
  refine (Derives.lin 1 2 (Derives.mulv a h hl) (Derives.mulv b h hl)).congr (fun σ => ?_)
    (by show (Lin a b).deg + P.deg ≤ d; rw [deg_Lin]; omega)
  simp only [Lin, Expr.eval]
  generalize σ a = A
  generalize σ b = B
  generalize P.eval σ = X
  revert A B X
  decide

theorem deg_Cherry (a u v : Nat) : (Cherry a u v).deg = 2 := rfl

/-- At the glued vertex x, with A = y_x − y_y, B = y_x − y_z, P = y_x − y_p, Q = y_x − y_q:
from A·P, B·Q and the edge y–z, P·Q = (BQ)(PB) + (AP)(BQ) + (AP)(QA) + 2·E(y,z)·PQ.
Each term is a degree-2 line times a degree-2 multiplier: degree 4. -/
theorem glue_cherry {d : Nat} {S : List Expr} (hd : 4 ≤ d) (x y z p q : Nat)
    (h1 : Derives d S (Cherry x y p)) (h2 : Derives d S (Cherry x z q))
    (hE : Derives d S (E y z)) : Derives d S (Cherry x p q) := by
  have d1 : (Cherry x y p).deg + 1 ≤ d := by rw [deg_Cherry]; omega
  have d2 : (Cherry x z q).deg + 1 ≤ d := by rw [deg_Cherry]; omega
  have dE : (E y z).deg + 1 ≤ d := by rw [deg_E]; omega
  have T1 := mulLin x p (mulLin x z h2 d2)
    (by simp only [Expr.deg, deg_Lin, deg_Cherry]; omega)
  have T2 := mulLin x q (mulLin x z h1 d1)
    (by simp only [Expr.deg, deg_Lin, deg_Cherry]; omega)
  have T3 := mulLin x y (mulLin x q h1 d1)
    (by simp only [Expr.deg, deg_Lin, deg_Cherry]; omega)
  have T4 := mulLin x q (mulLin x p hE dE)
    (by simp only [Expr.deg, deg_Lin, deg_E]; omega)
  refine (Derives.lin 1 1 (Derives.lin 1 1 T1 T2) (Derives.lin 1 2 T3 T4)).congr
    (fun σ => ?_) (by rw [deg_Cherry]; omega)
  simp only [Cherry, E, Lin, Expr.eval]
  generalize σ x = X
  generalize σ y = Y
  generalize σ z = Z
  generalize σ p = P
  generalize σ q = Q
  revert X Y Z P Q
  decide

/-- The new edge y–z next to y: from (y_y − y_x)(y_y − y_p) and y_x − y_z,
(y_y − y_p)(y_y − y_z) = (y_y − y_x)(y_y − y_p) + (y_y − y_p)(y_x − y_z). -/
theorem new_cherry {d : Nat} {S : List Expr} (hd : 2 ≤ d) (y x z p : Nat)
    (hc : Derives d S (Cherry y x p)) (hl : Derives d S (Lin x z)) :
    Derives d S (Cherry y p z) := by
  refine (Derives.lin 1 1 hc (mulLin y p hl (by rw [deg_Lin]; omega))).congr (fun σ => ?_)
    (by rw [deg_Cherry]; exact hd)
  simp only [Cherry, Lin, Expr.eval]
  generalize σ y = Y
  generalize σ x = X
  generalize σ z = Z
  generalize σ p = P
  revert Y X Z P
  decide

/-- K4's cherry: a vertex a joined to w, and a triangle u, v, w. With s = y_u + y_v + y_w
(from the triangle): (y_a − y_u)(y_a − y_v) = E(a,w) − E(u,v) + s·(y_u + y_v − y_w − y_a). -/
theorem k4_cherry_gen {d : Nat} {S : List Expr} (hd : 3 ≤ d) (a u v w : Nat)
    (huv : Derives d S (E u v)) (huw : Derives d S (E u w)) (hvw : Derives d S (E v w))
    (haw : Derives d S (E a w)) : Derives d S (Cherry a u v) := by
  have hs := triangle u v w hd huv huw hvw
  have hl : (Sum3 u v w).deg < d := by rw [deg_Sum3]; omega
  refine (Derives.lin 1 1
    (Derives.lin 1 1 (Derives.lin 1 2 haw huv)
      (Derives.lin 1 1 (Derives.mulv u hs hl) (Derives.mulv v hs hl)))
    (Derives.lin 2 2 (Derives.mulv w hs hl) (Derives.mulv a hs hl))).congr (fun σ => ?_)
    (by rw [deg_Cherry]; omega)
  simp only [Cherry, E, Lin, Sum3, Expr.eval]
  generalize σ a = A
  generalize σ u = U
  generalize σ v = V
  generalize σ w = W
  revert A U V W
  decide

theorem cherry_symm {d : Nat} {es : Edges} {a u v : Nat} (hd : 2 ≤ d)
    (h : CherryHolds d es a u v) : CherryHolds d es a v u := by
  unfold CherryHolds at *
  have hl : delU (delU es (a, v)) (a, u) = delU (delU es (a, u)) (a, v) := by
    unfold delU
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro g _
    rw [Bool.and_comm]
  rw [hl]
  refine h.congr (fun σ => ?_) (by rw [deg_Cherry]; exact hd)
  simp only [Cherry, Lin, Expr.eval]
  generalize σ a = A
  generalize σ u = U
  generalize σ v = V
  revert A U V
  decide

/-! ## The join -/

/-- The Hajós join with edges unordered: delete e₁ from G₁ and e₂ from G₂ (every copy, both
ways round), glue e₂'s first end onto e₁'s, shift the rest of G₂ above `off`, and add the edge
between the second ends. -/
def joinU (es₁ : Edges) (e₁ : Nat × Nat) (es₂ : Edges) (e₂ : Nat × Nat) (off : Nat) : Edges :=
  delU es₁ e₁ ++ (delU es₂ e₂).map (emap (glue e₁.1 e₂.1 off)) ++
    [(e₁.2, glue e₁.1 e₂.1 off e₂.2)]

theorem mem_joinU {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat} {f : Nat × Nat} :
    f ∈ joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off ↔
      f ∈ delU es₁ (x₁, y₁) ∨ f ∈ (delU es₂ (x₂, y₂)).map (emap (glue x₁ x₂ off)) ∨
        f = (y₁, glue x₁ x₂ off y₂) := by
  simp only [joinU, List.mem_append, List.mem_singleton, or_assoc]

/-- **Every cherry holds** at degree d: for each vertex a and any two different neighbours u, v
of a, removing a–u and a–v, degree d derives (y_a − y_u)·(y_a − y_v). -/
def Cherries (d : Nat) (es : Edges) : Prop :=
  ∀ a u v, u ≠ v → Adj es a u → Adj es a v → CherryHolds d es a u v

/-- The join's facts, with the gluing map abstracted to ρ. -/
structure Setup (es₁ es₂ H : Edges) (x₁ y₁ x₂ y₂ off : Nat) (ρ : Nat → Nat) : Prop where
  he₁ : (x₁, y₁) ∈ es₁
  he₂ : (x₂, y₂) ∈ es₂
  hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off
  hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2
  hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2
  ρx : ρ x₂ = x₁
  ρbig : ∀ v, v ≠ x₂ → off ≤ ρ v
  ρinj : ∀ u v, ρ u = ρ v → u = v
  memH : ∀ f, f ∈ H ↔ f ∈ delU es₁ (x₁, y₁) ∨ f ∈ (delU es₂ (x₂, y₂)).map (emap ρ) ∨
    f = (y₁, ρ y₂)

namespace Setup

variable {es₁ es₂ H : Edges} {x₁ y₁ x₂ y₂ off : Nat} {ρ : Nat → Nat}
  (S : Setup es₁ es₂ H x₁ y₁ x₂ y₂ off ρ)

include S

theorem x₁_lt : x₁ < off := (S.hoff _ S.he₁).1
theorem y₁_lt : y₁ < off := (S.hoff _ S.he₁).2
theorem xy₁ : x₁ ≠ y₁ := S.hl₁ _ S.he₁
theorem xy₂ : x₂ ≠ y₂ := S.hl₂ _ S.he₂
theorem z_big : off ≤ ρ y₂ := S.ρbig _ (Ne.symm S.xy₂)

theorem ρ_ne_y₁ (v : Nat) : ρ v ≠ y₁ := by
  intro h
  by_cases hv : v = x₂
  · subst hv
    rw [S.ρx] at h
    exact S.xy₁ h
  · have := S.ρbig v hv
    have := S.y₁_lt
    omega

/-- ρ v lands below `off` only at x₂ (on x₁). -/
theorem ρ_low {v : Nat} (h : ρ v < off) : v = x₂ := by
  by_cases hv : v = x₂
  · exact hv
  · have := S.ρbig v hv
    omega

theorem g1_lt {g : Nat × Nat} (hg : g ∈ delU es₁ (x₁, y₁)) : g.1 < off ∧ g.2 < off :=
  S.hoff g (mem_delU.1 hg).1

theorem copy_big {k : Nat × Nat} (hk : k ∈ es₂) : off ≤ ρ k.1 ∨ off ≤ ρ k.2 := by
  by_cases h1 : k.1 = x₂
  · right
    apply S.ρbig
    intro h2
    exact S.hl₂ k hk (h1.trans h2.symm)
  · exact Or.inl (S.ρbig _ h1)

theorem copy_ne_low {k g : Nat × Nat} (hk : k ∈ es₂) (hg : g.1 < off ∧ g.2 < off) :
    ¬ Same g (emap ρ k) := fun h => by
  have hb := S.copy_big hk
  rcases same_ends (same_comm h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : ρ k.1 = g.1 := h1
    have e2 : ρ k.2 = g.2 := h2
    omega
  · have e1 : ρ k.1 = g.2 := h1
    have e2 : ρ k.2 = g.1 := h2
    omega

theorem new_ne_low {g : Nat × Nat} (hg : g.1 < off ∧ g.2 < off) : ¬ Same g (y₁, ρ y₂) :=
  low_ne_high hg (Or.inr S.z_big)

theorem new_ne_copy (k : Nat × Nat) : ¬ Same (emap ρ k) (y₁, ρ y₂) := fun h => by
  rcases same_ends h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact S.ρ_ne_y₁ k.1 h1
  · exact S.ρ_ne_y₁ k.2 h2

theorem copy_same {k k' : Nat × Nat} (h : Same (emap ρ k) (emap ρ k')) : Same k k' := by
  rcases h with h | h
  · exact Or.inl (Prod.ext (S.ρinj _ _ (congrArg Prod.fst h)) (S.ρinj _ _ (congrArg Prod.snd h)))
  · exact Or.inr (Prod.ext (S.ρinj _ _ (congrArg Prod.fst h)) (S.ρinj _ _ (congrArg Prod.snd h)))

theorem mem_g1 {g : Nat × Nat} (hg : g ∈ delU es₁ (x₁, y₁)) : g ∈ H :=
  (S.memH g).2 (Or.inl hg)

theorem mem_copy {k : Nat × Nat} (hk : k ∈ delU es₂ (x₂, y₂)) : emap ρ k ∈ H :=
  (S.memH _).2 (Or.inr (Or.inl (List.mem_map.2 ⟨k, hk, rfl⟩)))

theorem mem_new : (y₁, ρ y₂) ∈ H := (S.memH _).2 (Or.inr (Or.inr rfl))

/-! ### Moving derivations from either graph into the join -/

/-- y_x₁ − y_z, from G₂ renamed, wherever every copy edge is present. -/
theorem lift2 {d : Nat} (t₂ : TightU d es₂) {R : Edges}
    (hcopy : ∀ g ∈ delU es₂ (x₂, y₂), emap ρ g ∈ R) : Derives d (edgeEqs R) (Lin x₁ (ρ y₂)) := by
  have h : Derives d ((edgeEqs (delU es₂ (x₂, y₂))).map (Expr.rename ρ)) (Lin (ρ x₂) (ρ y₂)) :=
    (t₂ _ S.he₂).rename ρ
  rw [S.ρx] at h
  refine h.mono fun q hq => ?_
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs_rename hq
  exact mem_edgeEqs.2 ⟨emap ρ g, hcopy g hg, rfl⟩

/-- y_x₁ − y_y₁, from G₁, wherever every G₁ edge of the join is present. -/
theorem lift1 {d : Nat} (t₁ : TightU d es₁) {R : Edges}
    (hg1 : ∀ g ∈ delU es₁ (x₁, y₁), g ∈ R) : Derives d (edgeEqs R) (Lin x₁ y₁) :=
  (t₁ _ S.he₁).mono (edgeEqs_sub hg1)

/-- A derivation from G₁'s edges moves into R: R must hold every edge it uses except the
deleted x₁–y₁, every copy edge, and the new edge. The deleted edge is rebuilt by the bridge. -/
theorem cut1 {d : Nat} (hd : 2 ≤ d) (t₂ : TightU d es₂) {Lsrc R : Edges} {P : Expr}
    (h : Derives d (edgeEqs Lsrc) P)
    (hsrc : ∀ g ∈ Lsrc, Same g (x₁, y₁) ∨ g ∈ R)
    (hcopy : ∀ g ∈ delU es₂ (x₂, y₂), emap ρ g ∈ R) (hnew : (y₁, ρ y₂) ∈ R) :
    Derives d (edgeEqs R) P := by
  have hE : Derives d (edgeEqs R) (E x₁ y₁) :=
    bridge x₁ y₁ (ρ y₂) hd (ax_edge (g := (y₁, ρ y₂)) hd hnew) (S.lift2 t₂ hcopy)
  refine h.cut fun q hq => ?_
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq
  rcases hsrc g hg with (rfl | rfl) | hgR
  · exact hE
  · exact E_swap hd hE
  · exact ax_edge hd hgR

/-- A derivation from G₂'s edges, renamed, moves into R: R must hold the image of every edge
it uses except the deleted x₂–y₂, every G₁ edge, and the new edge. The deleted edge's image
x₁–z is rebuilt by the bridge. -/
theorem cut2 {d : Nat} (hd : 2 ≤ d) (t₁ : TightU d es₁) {Lsrc R : Edges} {P : Expr}
    (h : Derives d ((edgeEqs Lsrc).map (Expr.rename ρ)) P)
    (hsrc : ∀ g ∈ Lsrc, Same g (x₂, y₂) ∨ emap ρ g ∈ R)
    (hg1 : ∀ g ∈ delU es₁ (x₁, y₁), g ∈ R) (hnew : (y₁, ρ y₂) ∈ R) :
    Derives d (edgeEqs R) P := by
  have hE : Derives d (edgeEqs R) (E x₁ (ρ y₂)) :=
    bridge' x₁ y₁ (ρ y₂) hd (ax_edge (g := (y₁, ρ y₂)) hd hnew) (S.lift1 t₁ hg1)
  refine h.cut fun q hq => ?_
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs_rename hq
  rcases hsrc g hg with (rfl | rfl) | hgR
  · show Derives d _ (E (ρ x₂) (ρ y₂))
    rw [S.ρx]
    exact hE
  · show Derives d _ (E (ρ y₂) (ρ x₂))
    rw [S.ρx]
    exact E_swap hd hE
  · exact ax_edge (g := emap ρ g) hd hgR

/-! ### Tightness -/

/-- **The join is tight** (edges unordered), at any degree d ≥ 2. -/
theorem tight {d : Nat} (hd : 2 ≤ d) (t₁ : TightU d es₁) (t₂ : TightU d es₂) : TightU d H := by
  intro f hf
  rcases (S.memH f).1 hf with hf1 | hf2 | rfl
  · -- an edge of G₁
    have hlow := S.g1_lt hf1
    refine S.cut1 hd t₂ (t₁ f (mem_delU.1 hf1).1) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hge, hgf⟩ := mem_delU.1 hg
      by_cases h1 : Same g (x₁, y₁)
      · exact Or.inl h1
      · exact Or.inr (mem_delU.2 ⟨S.mem_g1 (mem_delU.2 ⟨hge, h1⟩), hgf⟩)
    · intro g hg
      exact mem_delU.2 ⟨S.mem_copy hg, fun h => S.copy_ne_low (mem_delU.1 hg).1 hlow (same_comm h)⟩
    · exact mem_delU.2 ⟨S.mem_new, fun h => S.new_ne_low hlow (same_comm h)⟩
  · -- an edge of the copy of G₂
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf2
    obtain ⟨hke, hkne⟩ := mem_delU.1 hk
    have hbig := S.copy_big hke
    refine S.cut2 hd t₁ ((t₂ k hke).rename ρ) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hge, hgk⟩ := mem_delU.1 hg
      by_cases h2 : Same g (x₂, y₂)
      · exact Or.inl h2
      · exact Or.inr (mem_delU.2 ⟨S.mem_copy (mem_delU.2 ⟨hge, h2⟩),
          fun h => hgk (S.copy_same h)⟩)
    · intro g hg
      exact mem_delU.2 ⟨S.mem_g1 hg, low_ne_high (S.g1_lt hg) hbig⟩
    · exact mem_delU.2 ⟨S.mem_new, fun h => S.new_ne_copy k (same_comm h)⟩
  · -- the new edge y₁–z: y_y₁ − y_z = (y_x₁ − y_z) − (y_x₁ − y_y₁)
    have hR1 : ∀ g ∈ delU es₁ (x₁, y₁), g ∈ delU H (y₁, ρ y₂) := fun g hg =>
      mem_delU.2 ⟨S.mem_g1 hg, fun h => S.new_ne_low (S.g1_lt hg) h⟩
    have hR2 : ∀ g ∈ delU es₂ (x₂, y₂), emap ρ g ∈ delU H (y₁, ρ y₂) := fun g _ =>
      mem_delU.2 ⟨S.mem_copy ‹_›, fun h => S.new_ne_copy g h⟩
    refine (Derives.lin 2 1 (S.lift1 t₁ hR1) (S.lift2 t₂ hR2)).congr (fun σ => ?_)
      (by rw [deg_Lin]; omega)
    simp only [Lin, Expr.eval]
    generalize σ x₁ = X
    generalize σ y₁ = Y
    generalize σ (ρ y₂) = Z
    revert X Y Z
    decide

/-! ### Cherries -/

/-- Each edge at a in the join is a G₁ edge, a copy edge, or the new edge. -/
theorem adj_cases {a p : Nat} (h : Adj H a p) :
    (∃ g ∈ delU es₁ (x₁, y₁), Same g (a, p)) ∨
    (∃ k ∈ delU es₂ (x₂, y₂), Same (emap ρ k) (a, p)) ∨
    Same (y₁, ρ y₂) (a, p) := by
  rcases h with h | h
  · rcases (S.memH _).1 h with h1 | h2 | h3
    · exact Or.inl ⟨_, h1, Or.inl rfl⟩
    · obtain ⟨k, hk, hkeq⟩ := List.mem_map.1 h2
      exact Or.inr (Or.inl ⟨k, hk, Or.inl hkeq⟩)
    · exact Or.inr (Or.inr (Or.inl h3.symm))
  · rcases (S.memH _).1 h with h1 | h2 | h3
    · exact Or.inl ⟨_, h1, Or.inr rfl⟩
    · obtain ⟨k, hk, hkeq⟩ := List.mem_map.1 h2
      exact Or.inr (Or.inl ⟨k, hk, Or.inr hkeq⟩)
    · exact Or.inr (Or.inr (Or.inr h3.symm))

theorem low_of_same {g : Nat × Nat} (hg : g ∈ delU es₁ (x₁, y₁)) {a p : Nat}
    (h : Same g (a, p)) : a < off ∧ p < off := by
  have := S.g1_lt hg
  rcases same_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem copy_high {k : Nat × Nat} (hk : k ∈ es₂) {a p : Nat} (h : Same (emap ρ k) (a, p)) :
    off ≤ a ∨ off ≤ p := by
  have hb := S.copy_big hk
  rcases same_ends h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : ρ k.1 = a := h1
    have e2 : ρ k.2 = p := h2
    omega
  · have e1 : ρ k.1 = p := h1
    have e2 : ρ k.2 = a := h2
    omega

/-- Both edges from G₁: G₁'s cherry, with x₁–y₁ rebuilt. -/
theorem case_GG {d : Nat} (hd : 2 ≤ d) (t₂ : TightU d es₂) (c₁ : Cherries d es₁)
    {a p q : Nat} (hpq : p ≠ q) {g g' : Nat × Nat}
    (hg : g ∈ delU es₁ (x₁, y₁)) (hga : Same g (a, p))
    (hg' : g' ∈ delU es₁ (x₁, y₁)) (hga' : Same g' (a, q)) :
    CherryHolds d H a p q := by
  have lp := S.low_of_same hg hga
  have lq := S.low_of_same hg' hga'
  have hc := c₁ a p q hpq (adj_of_same (mem_delU.1 hg).1 hga) (adj_of_same (mem_delU.1 hg').1 hga')
  unfold CherryHolds at hc ⊢
  refine S.cut1 hd t₂ hc ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfe, hfp, hfq⟩ := mem_delU2.1 hf
    by_cases h1 : Same f (x₁, y₁)
    · exact Or.inl h1
    · exact Or.inr (mem_delU2.2 ⟨S.mem_g1 (mem_delU.2 ⟨hfe, h1⟩), hfp, hfq⟩)
  · intro k hk
    have hke := (mem_delU.1 hk).1
    exact mem_delU2.2 ⟨S.mem_copy hk,
      fun h => S.copy_ne_low (g := (a, p)) hke lp (same_comm h),
      fun h => S.copy_ne_low (g := (a, q)) hke lq (same_comm h)⟩
  · exact mem_delU2.2 ⟨S.mem_new,
      fun h => S.new_ne_low (g := (a, p)) lp (same_comm h),
      fun h => S.new_ne_low (g := (a, q)) lq (same_comm h)⟩

/-- Both edges from the copy of G₂: G₂'s cherry, renamed, with x₁–z rebuilt. -/
theorem case_CC {d : Nat} (hd : 2 ≤ d) (t₁ : TightU d es₁) (c₂ : Cherries d es₂)
    {a p q : Nat} (hpq : p ≠ q) {k k' : Nat × Nat}
    (hk : k ∈ delU es₂ (x₂, y₂)) (hka : Same (emap ρ k) (a, p))
    (hk' : k' ∈ delU es₂ (x₂, y₂)) (hka' : Same (emap ρ k') (a, q)) :
    CherryHolds d H a p q := by
  have hb := S.copy_high (mem_delU.1 hk).1 hka
  have hb' := S.copy_high (mem_delU.1 hk').1 hka'
  obtain ⟨a', p', ha, hp, hkk⟩ : ∃ a' p', ρ a' = a ∧ ρ p' = p ∧ Same k (a', p') := by
    rcases same_ends hka with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k.1, k.2, h1, h2, Or.inl rfl⟩
    · exact ⟨k.2, k.1, h2, h1, Or.inr rfl⟩
  obtain ⟨a'', q', ha', hq, hkk'⟩ : ∃ a'' q', ρ a'' = a ∧ ρ q' = q ∧ Same k' (a'', q') := by
    rcases same_ends hka' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k'.1, k'.2, h1, h2, Or.inl rfl⟩
    · exact ⟨k'.2, k'.1, h2, h1, Or.inr rfl⟩
  have haa : a'' = a' := S.ρinj _ _ (ha'.trans ha.symm)
  subst haa ha hp hq
  have hpq' : p' ≠ q' := fun h => hpq (by rw [h])
  have hc := c₂ a'' p' q' hpq' (adj_of_same (mem_delU.1 hk).1 hkk)
    (adj_of_same (mem_delU.1 hk').1 hkk')
  unfold CherryHolds at hc ⊢
  refine S.cut2 hd t₁ (hc.rename ρ) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfe, hfp, hfq⟩ := mem_delU2.1 hf
    by_cases h2 : Same f (x₂, y₂)
    · exact Or.inl h2
    · exact Or.inr (mem_delU2.2 ⟨S.mem_copy (mem_delU.2 ⟨hfe, h2⟩),
        fun h => hfp (S.copy_same (k' := (a'', p')) h),
        fun h => hfq (S.copy_same (k' := (a'', q')) h)⟩)
  · intro g hg
    exact mem_delU2.2 ⟨S.mem_g1 hg, low_ne_high (S.g1_lt hg) hb, low_ne_high (S.g1_lt hg) hb'⟩
  · exact mem_delU2.2 ⟨S.mem_new,
      fun h => S.new_ne_copy (a'', p') (same_comm h),
      fun h => S.new_ne_copy (a'', q') (same_comm h)⟩

/-- At the glued vertex, one edge from each graph: both cherries at x and the new edge. -/
theorem case_GC {d : Nat} (hd : 4 ≤ d) (c₁ : Cherries d es₁) (c₂ : Cherries d es₂)
    {a p q : Nat} {g k' : Nat × Nat}
    (hg : g ∈ delU es₁ (x₁, y₁)) (hga : Same g (a, p))
    (hk' : k' ∈ delU es₂ (x₂, y₂)) (hka' : Same (emap ρ k') (a, q)) :
    CherryHolds d H a p q := by
  have lp := S.low_of_same hg hga
  obtain ⟨hk'e, hk'ne⟩ := mem_delU.1 hk'
  -- a is the glued vertex x₁ = ρ x₂, and q = ρ q' for x₂'s neighbour q'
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
  have hq'x : q' ≠ x₂ := fun h => S.hl₂ k' hk'e (by rcases same_ends hkq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega)
  have hq'y : y₂ ≠ q' := fun h => hk'ne (by subst h; exact hkq)
  have hpy : y₁ ≠ p := fun h => (mem_delU.1 hg).2 (by subst h; exact hga)
  have hqb : off ≤ ρ q' := S.ρbig q' hq'x
  have hlow : (x₁, p).1 < off ∧ (x₁, p).2 < off := lp
  -- the cherry of G₁ at x₁ with y₁ and p
  have C1 : Derives d (edgeEqs (delU (delU H (x₁, p)) (x₁, ρ q'))) (Cherry x₁ y₁ p) := by
    refine (c₁ x₁ y₁ p hpy (Or.inl S.he₁) (adj_of_same (mem_delU.1 hg).1 hga)).mono
      (edgeEqs_sub fun f hf => ?_)
    obtain ⟨hfe, hf1, hfp⟩ := mem_delU2.1 hf
    exact mem_delU2.2 ⟨S.mem_g1 (mem_delU.2 ⟨hfe, hf1⟩), hfp,
      low_ne_high (S.hoff f hfe) (Or.inr hqb)⟩
  -- the cherry of G₂ at x₂ with y₂ and q', renamed
  have C2 : Derives d (edgeEqs (delU (delU H (x₁, p)) (x₁, ρ q'))) (Cherry x₁ (ρ y₂) (ρ q')) := by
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
  have hE : Derives d (edgeEqs (delU (delU H (x₁, p)) (x₁, ρ q'))) (E y₁ (ρ y₂)) :=
    ax_edge (g := (y₁, ρ y₂)) (by omega) (mem_delU2.2 ⟨S.mem_new,
      fun h => S.new_ne_low hlow (same_comm h),
      fun h => S.new_ne_copy (x₂, q') (by
        show Same (ρ x₂, ρ q') (y₁, ρ y₂)
        rw [S.ρx]
        exact same_comm h)⟩)
  exact glue_cherry hd x₁ y₁ (ρ y₂) p (ρ q') C1 C2 hE

/-- One edge from G₁ at y₁, the other the new edge y₁–z: G₁'s cherry at y₁ with x₁, and
y_x₁ = y_z from G₂. -/
theorem case_GN {d : Nat} (hd : 2 ≤ d) (t₂ : TightU d es₂) (c₁ : Cherries d es₁)
    {a p q : Nat} {g : Nat × Nat}
    (hg : g ∈ delU es₁ (x₁, y₁)) (hga : Same g (a, p)) (hn : Same (y₁, ρ y₂) (a, q)) :
    CherryHolds d H a p q := by
  have lp := S.low_of_same hg hga
  have hz := S.z_big
  obtain ⟨ha, hq⟩ : a = y₁ ∧ q = ρ y₂ := by
    rcases same_ends hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
    · have : ρ y₂ = a := h2
      omega
  subst a q
  have hpx : x₁ ≠ p := fun h => (mem_delU.1 hg).2 (by subst h; exact same_flip.1 hga)
  have hlow : (y₁, p).1 < off ∧ (y₁, p).2 < off := lp
  have C : Derives d (edgeEqs (delU (delU H (y₁, p)) (y₁, ρ y₂))) (Cherry y₁ x₁ p) := by
    refine (c₁ y₁ x₁ p hpx (Or.inr S.he₁) (adj_of_same (mem_delU.1 hg).1 hga)).mono
      (edgeEqs_sub fun f hf => ?_)
    obtain ⟨hfe, hf1, hfp⟩ := mem_delU2.1 hf
    exact mem_delU2.2 ⟨S.mem_g1 (mem_delU.2 ⟨hfe, fun h => hf1 (same_flip.2 h)⟩), hfp,
      low_ne_high (S.hoff f hfe) (Or.inr hz)⟩
  have L : Derives d (edgeEqs (delU (delU H (y₁, p)) (y₁, ρ y₂))) (Lin x₁ (ρ y₂)) :=
    S.lift2 t₂ fun k hk => mem_delU2.2 ⟨S.mem_copy hk,
      fun h => S.copy_ne_low (mem_delU.1 hk).1 hlow (same_comm h), S.new_ne_copy k⟩
  exact new_cherry hd y₁ x₁ (ρ y₂) p C L

/-- One edge from the copy at z, the other the new edge z–y₁: G₂'s cherry at y₂ with x₂
(renamed), and y_x₁ = y_y₁ from G₁. -/
theorem case_CN {d : Nat} (hd : 2 ≤ d) (t₁ : TightU d es₁) (c₂ : Cherries d es₂)
    {a p q : Nat} {k : Nat × Nat}
    (hk : k ∈ delU es₂ (x₂, y₂)) (hka : Same (emap ρ k) (a, p)) (hn : Same (y₁, ρ y₂) (a, q)) :
    CherryHolds d H a p q := by
  obtain ⟨hke, hkne⟩ := mem_delU.1 hk
  have hb := S.copy_high hke hka
  obtain ⟨ha, hq⟩ : a = ρ y₂ ∧ q = y₁ := by
    rcases same_ends hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have e : a = y₁ := h1.symm
      rcases same_ends hka with ⟨k1, _⟩ | ⟨_, k2⟩
      · exact S.ρ_ne_y₁ k.1 (k1.trans e)
      · exact S.ρ_ne_y₁ k.2 (k2.trans e)
    · exact ⟨h2.symm, h1.symm⟩
  subst a q
  obtain ⟨p', hp, hkp⟩ : ∃ p', ρ p' = p ∧ Same k (y₂, p') := by
    rcases same_ends hka with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hy : k.1 = y₂ := S.ρinj _ _ h1
      exact ⟨k.2, h2, Or.inl (Prod.ext hy rfl)⟩
    · have hy : k.2 = y₂ := S.ρinj _ _ h2
      exact ⟨k.1, h1, Or.inr (Prod.ext rfl hy)⟩
  subst p
  have hpx : x₂ ≠ p' := fun h => hkne (by subst h; exact same_flip.1 hkp)
  have C : Derives d (edgeEqs (delU (delU H (ρ y₂, ρ p')) (ρ y₂, y₁)))
      (Cherry (ρ y₂) x₁ (ρ p')) := by
    have h := (c₂ y₂ x₂ p' hpx (Or.inr S.he₂) (adj_of_same hke hkp)).rename ρ
    have hr : Expr.rename ρ (Cherry y₂ x₂ p') = Cherry (ρ y₂) x₁ (ρ p') := by
      show Cherry (ρ y₂) (ρ x₂) (ρ p') = _
      rw [S.ρx]
    rw [hr] at h
    refine h.mono fun r hr' => ?_
    obtain ⟨f, hf, rfl⟩ := mem_edgeEqs_rename hr'
    obtain ⟨hfe, hf2, hfp⟩ := mem_delU2.1 hf
    exact mem_edgeEqs.2 ⟨emap ρ f, mem_delU2.2 ⟨
      S.mem_copy (mem_delU.2 ⟨hfe, fun h => hf2 (same_flip.2 h)⟩),
      fun h => hfp (S.copy_same (k' := (y₂, p')) h),
      fun h => S.new_ne_copy f (same_flip.1 h)⟩, rfl⟩
  have L : Derives d (edgeEqs (delU (delU H (ρ y₂, ρ p')) (ρ y₂, y₁))) (Lin x₁ y₁) :=
    S.lift1 t₁ fun g hg => mem_delU2.2 ⟨S.mem_g1 hg, low_ne_high (S.g1_lt hg) hb,
      low_ne_high (S.g1_lt hg) (Or.inl S.z_big)⟩
  exact new_cherry hd (ρ y₂) x₁ y₁ (ρ p') C L

/-- **Every cherry of the join holds**, at any degree d ≥ 4. -/
theorem cherries {d : Nat} (hd : 4 ≤ d) (t₁ : TightU d es₁) (t₂ : TightU d es₂)
    (c₁ : Cherries d es₁) (c₂ : Cherries d es₂) : Cherries d H := by
  have hd2 : 2 ≤ d := by omega
  intro a p q hpq hap haq
  rcases S.adj_cases hap with ⟨g, hg, hga⟩ | ⟨k, hk, hka⟩ | hna <;>
    rcases S.adj_cases haq with ⟨g', hg', hga'⟩ | ⟨k', hk', hka'⟩ | hna'
  · exact S.case_GG hd2 t₂ c₁ hpq hg hga hg' hga'
  · exact S.case_GC hd c₁ c₂ hg hga hk' hka'
  · exact S.case_GN hd2 t₂ c₁ hg hga hna'
  · exact cherry_symm hd2 (S.case_GC hd c₁ c₂ hg' hga' hk hka)
  · exact S.case_CC hd2 t₁ c₂ hpq hk hka hk' hka'
  · exact S.case_CN hd2 t₁ c₂ hk hka hna'
  · exact cherry_symm hd2 (S.case_GN hd2 t₂ c₁ hg' hga' hna)
  · exact cherry_symm hd2 (S.case_CN hd2 t₁ c₂ hk' hka' hna)
  · exfalso
    have hy := S.ρ_ne_y₁ y₂
    rcases same_ends hna with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases same_ends hna' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only at h1 h2 h3 h4 <;> omega

end Setup

/-! ## The join with `glue` -/

theorem setup_joinU {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    (he₁ : (x₁, y₁) ∈ es₁) (he₂ : (x₂, y₂) ∈ es₂)
    (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2) (hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2) :
    Setup es₁ es₂ (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off) x₁ y₁ x₂ y₂ off (glue x₁ x₂ off) where
  he₁ := he₁
  he₂ := he₂
  hoff := hoff
  hl₁ := hl₁
  hl₂ := hl₂
  ρx := glue_x x₁ x₂ off
  ρbig := fun v hv => by rw [glue_ne hv]; omega
  ρinj := fun _ _ h => glue_inj (hoff _ he₁).1 h
  memH := fun _ => mem_joinU

/-- **Joins keep tightness** (edges unordered), at any degree d ≥ 2. -/
theorem joinU_tight {d : Nat} (hd : 2 ≤ d) {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    (he₁ : (x₁, y₁) ∈ es₁) (he₂ : (x₂, y₂) ∈ es₂)
    (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2) (hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2)
    (t₁ : TightU d es₁) (t₂ : TightU d es₂) :
    TightU d (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off) :=
  (setup_joinU he₁ he₂ hoff hl₁ hl₂).tight hd t₁ t₂

/-- **Joins keep every cherry**, at degree 4: if both graphs are tight and every cherry holds
in both, every cherry holds in the join. -/
theorem joinU_cherries {d : Nat} (hd : 4 ≤ d) {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    (he₁ : (x₁, y₁) ∈ es₁) (he₂ : (x₂, y₂) ∈ es₂)
    (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2) (hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2)
    (t₁ : TightU d es₁) (t₂ : TightU d es₂) (c₁ : Cherries d es₁) (c₂ : Cherries d es₂) :
    Cherries d (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off) :=
  (setup_joinU he₁ he₂ hoff hl₁ hl₂).cherries hd t₁ t₂ c₁ c₂

theorem joinU_noloops {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    (he₁ : (x₁, y₁) ∈ es₁) (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2) (hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2) :
    ∀ f ∈ joinU es₁ (x₁, y₁) es₂ (x₂, y₂) off, f.1 ≠ f.2 := by
  have hx₁ : x₁ < off := (hoff _ he₁).1
  have hy₁ : y₁ < off := (hoff _ he₁).2
  have hxy₁ : x₁ ≠ y₁ := hl₁ _ he₁
  intro f hf
  rcases mem_joinU.1 hf with hf | hf | rfl
  · exact hl₁ f (mem_delU.1 hf).1
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    intro h
    have h' : glue x₁ x₂ off g.1 = glue x₁ x₂ off g.2 := h
    exact hl₂ g (mem_delU.1 hg).1 (glue_inj hx₁ h')
  · show y₁ ≠ glue x₁ x₂ off y₂
    rcases glue_cases x₁ x₂ off y₂ with h | h <;> omega

theorem tightU_lift {d d' : Nat} {es : Edges} (t : TightU d es) (h : d ≤ d') : TightU d' es :=
  fun e he => (t e he).lift h

theorem cherries_lift {d d' : Nat} {es : Edges} (c : Cherries d es) (h : d ≤ d') :
    Cherries d' es :=
  fun a u v huv hu hv => (c a u v huv hu hv).lift h

/-! ## The base: K4 -/

instance (es : Edges) (a b : Nat) : Decidable (Adj es a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ es ∨ (b, a) ∈ es))

/-- A cherry of K4's shape: with the triangle u, v, w and the edge a–w still present. -/
theorem cherry_of_k4 {d : Nat} (hd : 3 ≤ d) {es : Edges} {a u v w : Nat}
    (h1 : Adj (delU (delU es (a, u)) (a, v)) u v) (h2 : Adj (delU (delU es (a, u)) (a, v)) u w)
    (h3 : Adj (delU (delU es (a, u)) (a, v)) v w) (h4 : Adj (delU (delU es (a, u)) (a, v)) a w) :
    CherryHolds d es a u v := by
  have e : ∀ {x y : Nat}, Adj (delU (delU es (a, u)) (a, v)) x y →
      Derives d (edgeEqs (delU (delU es (a, u)) (a, v))) (E x y) := by
    intro x y h
    rcases h with h | h
    · exact ax_edge (g := (x, y)) (by omega) h
    · exact E_swap (by omega) (ax_edge (g := (y, x)) (by omega) h)
  exact k4_cherry_gen hd a u v w (e h1) (e h2) (e h3) (e h4)

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
/-- For every cherry of K4: with w = 6 − a − u − v, the fourth vertex, the triangle u, v, w
and the edge a–w are still present (a finite check over 64 cases). -/
theorem k4_witness : ∀ a, a < 4 → ∀ u, u < 4 → ∀ v, v < 4 → u ≠ v → Adj k4 a u → Adj k4 a v →
    Adj (delU (delU k4 (a, u)) (a, v)) u v ∧
      Adj (delU (delU k4 (a, u)) (a, v)) u (6 - a - u - v) ∧
      Adj (delU (delU k4 (a, u)) (a, v)) v (6 - a - u - v) ∧
      Adj (delU (delU k4 (a, u)) (a, v)) a (6 - a - u - v) := by
  decide

theorem k4_vertices {a b : Nat} (h : Adj k4 a b) : a < 4 ∧ b < 4 := by
  have hv : vbound k4 = 4 := rfl
  rcases h with h | h
  · have := lt_vbound h
    rw [hv] at this
    exact ⟨this.1, this.2⟩
  · have := lt_vbound h
    rw [hv] at this
    exact ⟨this.2, this.1⟩

/-- **Every cherry of K4 holds**, at degree 3. -/
theorem k4_cherries : Cherries 3 k4 := by
  intro a u v huv hau hav
  obtain ⟨ha, hu⟩ := k4_vertices hau
  obtain ⟨-, hv⟩ := k4_vertices hav
  obtain ⟨h1, h2, h3, h4⟩ := k4_witness a ha u hu v hv huv hau hav
  exact cherry_of_k4 (Nat.le_refl 3) h1 h2 h3 h4

theorem k4_tightU : TightU 3 k4 := tightU_of_tight k4_tight (by decide)

/-! ## Every graph built from K4 by joins -/

/-- Graphs built from K4 by joins (edges unordered); each join shifts the second graph above
the first one's vertices. -/
inductive BuiltJ : Edges → Prop
  | base : BuiltJ k4
  | join {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ : Nat} :
      BuiltJ es₁ → BuiltJ es₂ → (x₁, y₁) ∈ es₁ → (x₂, y₂) ∈ es₂ →
      BuiltJ (joinU es₁ (x₁, y₁) es₂ (x₂, y₂) (vbound es₁))

/-- **Every graph built from K4 by joins is tight at degree 4, and every cherry holds at
degree 4.** -/
theorem builtJ_props {es : Edges} (h : BuiltJ es) :
    TightU 4 es ∧ Cherries 4 es ∧ (∀ g ∈ es, g.1 ≠ g.2) := by
  induction h with
  | base =>
    exact ⟨tightU_lift k4_tightU (by decide), cherries_lift k4_cherries (by decide), by decide⟩
  | @join es₁ es₂ x₁ y₁ x₂ y₂ _ _ he₁ he₂ ih₁ ih₂ =>
    have hoff : ∀ g ∈ es₁, g.1 < vbound es₁ ∧ g.2 < vbound es₁ := fun g hg => lt_vbound hg
    exact ⟨joinU_tight (by decide) he₁ he₂ hoff ih₁.2.2 ih₂.2.2 ih₁.1 ih₂.1,
      joinU_cherries (by decide) he₁ he₂ hoff ih₁.2.2 ih₂.2.2 ih₁.1 ih₂.1 ih₁.2.1 ih₂.2.1,
      joinU_noloops he₁ hoff ih₁.2.2 ih₂.2.2⟩

end PCJoin
