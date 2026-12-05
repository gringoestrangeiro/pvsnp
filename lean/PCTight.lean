/-!
# Joins keep tightness (proof)

`Tight.lean` checks tightness by running the closed loop. This file proves it: every graph
built from K4 by Hajós joins is tight at degree 3, so at degree 4, and degree 4 derives
1 = 0 from its edge equations.

**Rules.** Polynomials over GF(3) in vertex variables y_v. `Derives d S p` says p is derived
at degree d from the axioms S with the closed loop's four moves:
* `ax`: an axiom of degree ≤ d;
* `lin`: a·p + b·q from derived p and q (a, b in GF(3));
* `mulv`: y_v · p from a derived p of degree below d;
* `congr`: replace p by any q of degree ≤ d with the same value at every point of GF(3)^n.
  This is the loop's reduction y³ = y: two polynomials with every exponent at most 2 have
  the same values everywhere exactly when they are equal.

**Objects.**
* `E a b` = (y_a − y_b)² − 1, the edge equation: zero exactly when y_a ≠ y_b.
* `Lin a b` = y_a − y_b.
* `Tight d es`: for every edge a–b of es, removing it (every copy), degree d derives
  y_a − y_b.

**Results.**
* `Derives.sound`: a derived line is zero at every point where all the axioms are zero.
* `k4_tight`: K4 is tight at degree 3.
* `join_tight`: the Hajós join of two tight graphs is tight, at any degree d ≥ 2.
* `built_tight`, `built_refuted`: every graph built from K4 by joins is tight at degree 4,
  and degree 4 derives 1 = 0 from its edge equations.
* `chain_refuted`: every level of the join chain that `hajos` runs, not just levels 1–10.

**Not covered.**
* Merges (identifying two non-adjacent vertices), the other Hajós step.
* The closed loop's code. This file is about its rules. That the program's closure contains
  everything these rules derive is a separate proof. `PCCert` proves the other direction:
  the program's answers are correct.
-/

namespace PCTight

/-! ## Expressions -/

/-- Polynomial expressions over GF(3) in the vertex variables `var v`. -/
inductive Expr where
  | const (c : Fin 3)
  | var (v : Nat)
  | add (p q : Expr)
  | mul (p q : Expr)

namespace Expr

/-- The value at the point σ (one value in GF(3) per vertex). -/
def eval (σ : Nat → Fin 3) : Expr → Fin 3
  | const c => c
  | var v => σ v
  | add p q => p.eval σ + q.eval σ
  | mul p q => p.eval σ * q.eval σ

/-- The degree as written. -/
def deg : Expr → Nat
  | const _ => 0
  | var _ => 1
  | add p q => max p.deg q.deg
  | mul p q => p.deg + q.deg

/-- Rename the variables. -/
def rename (ρ : Nat → Nat) : Expr → Expr
  | const c => const c
  | var v => var (ρ v)
  | add p q => add (p.rename ρ) (q.rename ρ)
  | mul p q => mul (p.rename ρ) (q.rename ρ)

theorem eval_rename (ρ : Nat → Nat) (σ : Nat → Fin 3) (p : Expr) :
    (p.rename ρ).eval σ = p.eval (fun v => σ (ρ v)) := by
  induction p with
  | const c => rfl
  | var v => rfl
  | add p q ihp ihq => simp only [rename, eval, ihp, ihq]
  | mul p q ihp ihq => simp only [rename, eval, ihp, ihq]

theorem deg_rename (ρ : Nat → Nat) (p : Expr) : (p.rename ρ).deg = p.deg := by
  induction p with
  | const c => rfl
  | var v => rfl
  | add p q ihp ihq => simp only [rename, deg, ihp, ihq]
  | mul p q ihp ihq => simp only [rename, deg, ihp, ihq]

end Expr

/-- y_a − y_b, written y_a + 2·y_b. -/
def Lin (a b : Nat) : Expr := .add (.var a) (.mul (.const 2) (.var b))

/-- The edge equation (y_a − y_b)² − 1, written (y_a + 2·y_b)² + 2. -/
def E (a b : Nat) : Expr := .add (.mul (Lin a b) (Lin a b)) (.const 2)

/-- y_a + y_b + y_c. -/
def Sum3 (a b c : Nat) : Expr := .add (.add (.var a) (.var b)) (.var c)

theorem deg_Lin (a b : Nat) : (Lin a b).deg = 1 := rfl
theorem deg_E (a b : Nat) : (E a b).deg = 2 := rfl
theorem deg_Sum3 (a b c : Nat) : (Sum3 a b c).deg = 1 := rfl

/-- The edge equation is zero exactly when the two endpoints get different values. -/
theorem eval_E (σ : Nat → Fin 3) (a b : Nat) : (E a b).eval σ = 0 ↔ σ a ≠ σ b := by
  simp only [E, Lin, Expr.eval]
  generalize σ a = A; generalize σ b = B
  revert A B; decide

/-! ## Derivations at degree d -/

/-- Derivations at degree d from the axioms S: the closed loop's four moves. -/
inductive Derives (d : Nat) (S : List Expr) : Expr → Prop
  | ax {p} : p ∈ S → p.deg ≤ d → Derives d S p
  | lin {p q} (a b : Fin 3) : Derives d S p → Derives d S q →
      Derives d S (.add (.mul (.const a) p) (.mul (.const b) q))
  | mulv {p} (v : Nat) : Derives d S p → p.deg < d → Derives d S (.mul (.var v) p)
  | congr {p q} : Derives d S p → (∀ σ, p.eval σ = q.eval σ) → q.deg ≤ d → Derives d S q

namespace Derives

variable {d : Nat} {S T : List Expr}

/-- Every derived line has degree at most d. -/
theorem deg_le {p : Expr} (h : Derives d S p) : p.deg ≤ d := by
  induction h with
  | ax _ hd => exact hd
  | lin _ _ _ _ ihp ihq => simp only [Expr.deg]; omega
  | mulv _ _ hlt _ => simp only [Expr.deg]; omega
  | congr _ _ hd _ => exact hd

/-- More axioms derive at least as much. -/
theorem mono {p : Expr} (h : Derives d S p) (hST : ∀ q ∈ S, q ∈ T) : Derives d T p := by
  induction h with
  | ax hm hd => exact .ax (hST _ hm) hd
  | lin a b _ _ ihp ihq => exact .lin a b ihp ihq
  | mulv v _ hlt ih => exact .mulv v ih hlt
  | congr _ hf hd ih => exact .congr ih hf hd

/-- Derived axioms: if T derives every axiom of S, T derives everything S derives. -/
theorem cut {p : Expr} (h : Derives d S p) (hST : ∀ q ∈ S, Derives d T q) : Derives d T p := by
  induction h with
  | ax hm _ => exact hST _ hm
  | lin a b _ _ ihp ihq => exact .lin a b ihp ihq
  | mulv v _ hlt ih => exact .mulv v ih hlt
  | congr _ hf hd ih => exact .congr ih hf hd

/-- A higher degree derives at least as much. -/
theorem lift {p : Expr} {d' : Nat} (h : Derives d S p) (hdd : d ≤ d') : Derives d' S p := by
  induction h with
  | ax hm hd => exact .ax hm (Nat.le_trans hd hdd)
  | lin a b _ _ ihp ihq => exact .lin a b ihp ihq
  | mulv v _ hlt ih => exact .mulv v ih (Nat.lt_of_lt_of_le hlt hdd)
  | congr _ hf hd ih => exact .congr ih hf (Nat.le_trans hd hdd)

/-- Rename the variables of a derivation. -/
theorem rename {p : Expr} (ρ : Nat → Nat) (h : Derives d S p) :
    Derives d (S.map (Expr.rename ρ)) (p.rename ρ) := by
  induction h with
  | ax hm hd => exact .ax (List.mem_map.2 ⟨_, hm, rfl⟩) (by rw [Expr.deg_rename]; exact hd)
  | lin a b _ _ ihp ihq => exact .lin a b ihp ihq
  | mulv v _ hlt ih => exact .mulv (ρ v) ih (by rw [Expr.deg_rename]; exact hlt)
  | congr _ hf hd ih =>
    exact .congr ih (fun σ => by rw [Expr.eval_rename, Expr.eval_rename]; exact hf _)
      (by rw [Expr.deg_rename]; exact hd)

/-- **Soundness:** a derived line is zero at every point where all the axioms are zero. -/
theorem sound {p : Expr} (h : Derives d S p) (σ : Nat → Fin 3)
    (hσ : ∀ q ∈ S, q.eval σ = 0) : p.eval σ = 0 := by
  induction h with
  | ax hm _ => exact hσ _ hm
  | lin a b _ _ ihp ihq =>
    simp only [Expr.eval, ihp, ihq]
    revert a b; decide
  | mulv v _ _ ih =>
    simp only [Expr.eval, ih]
    generalize σ v = x; revert x; decide
  | congr _ hf _ ih => rw [← hf]; exact ih

end Derives

/-! ## Edge lists -/

/-- A graph as a list of edges. -/
abbrev Edges := List (Nat × Nat)

/-- The edge equations. -/
def edgeEqs (es : Edges) : List Expr := es.map fun g => E g.1 g.2

/-- Remove an edge (every copy of it). -/
def del (es : Edges) (e : Nat × Nat) : Edges := es.filter fun g => g ≠ e

/-- **Tight at degree d:** for every edge a–b, removing it, degree d derives y_a − y_b. -/
def Tight (d : Nat) (es : Edges) : Prop :=
  ∀ e ∈ es, Derives d (edgeEqs (del es e)) (Lin e.1 e.2)

theorem mem_del {es : Edges} {e g : Nat × Nat} : g ∈ del es e ↔ g ∈ es ∧ g ≠ e := by
  simp [del]

theorem mem_edgeEqs {es : Edges} {q : Expr} : q ∈ edgeEqs es ↔ ∃ g ∈ es, E g.1 g.2 = q := by
  simp [edgeEqs]

theorem mem_edgeEqs_rename {es : Edges} {ρ : Nat → Nat} {q : Expr}
    (h : q ∈ (edgeEqs es).map (Expr.rename ρ)) : ∃ g ∈ es, E (ρ g.1) (ρ g.2) = q := by
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq'
  exact ⟨g, hg, rfl⟩

theorem edgeEqs_sub {A B : Edges} (h : ∀ g ∈ A, g ∈ B) : ∀ q ∈ edgeEqs A, q ∈ edgeEqs B := by
  intro q hq
  obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq
  exact mem_edgeEqs.2 ⟨g, h g hg, rfl⟩

/-- An edge's equation is an axiom (degree 2). -/
theorem ax_edge {d : Nat} {es : Edges} {g : Nat × Nat} (hd : 2 ≤ d) (h : g ∈ es) :
    Derives d (edgeEqs es) (E g.1 g.2) :=
  .ax (mem_edgeEqs.2 ⟨g, h, rfl⟩) (by rw [deg_E]; exact hd)

/-- An edge's equation in either orientation: E is symmetric. -/
theorem ax_edge' {d : Nat} {es : Edges} {a b : Nat} (hd : 2 ≤ d)
    (h : (a, b) ∈ es ∨ (b, a) ∈ es) : Derives d (edgeEqs es) (E a b) := by
  rcases h with h | h
  · exact ax_edge hd h
  · have h' : Derives d (edgeEqs es) (E b a) := ax_edge hd h
    refine h'.congr (fun σ => ?_) (by rw [deg_E]; exact hd)
    simp only [E, Lin, Expr.eval]
    generalize σ a = A; generalize σ b = B
    revert A B; decide

/-! ## Small derivations -/

/-- y_a − y_b with the edge a–b: degree 2 derives the constant 1, since
E(a,b) + 2·(y_a·L + 2·y_b·L) = 2 with L = y_a − y_b. -/
theorem refute_of_edge {d : Nat} {S : List Expr} (a b : Nat) (hd : 2 ≤ d)
    (hE : Derives d S (E a b)) (hL : Derives d S (Lin a b)) : Derives d S (.const 1) := by
  have hl : (Lin a b).deg < d := by rw [deg_Lin]; omega
  have h2 := Derives.lin 1 2 hE (Derives.lin 1 2 (Derives.mulv a hL hl) (Derives.mulv b hL hl))
  refine (Derives.lin 2 0 h2 h2).congr (fun σ => ?_) (Nat.zero_le d)
  simp only [E, Lin, Expr.eval]
  generalize σ a = A; generalize σ b = B
  revert A B; decide

/-- Bridge: E(y,z) and y_x − y_z give E(x,y) at degree 2, since
E(x,y) = E(y,z) + (y_x + y_y + y_z)·(y_x − y_z). -/
theorem bridge {d : Nat} {S : List Expr} (x y z : Nat) (hd : 2 ≤ d)
    (hE : Derives d S (E y z)) (hL : Derives d S (Lin x z)) : Derives d S (E x y) := by
  have hl : (Lin x z).deg < d := by rw [deg_Lin]; omega
  refine (Derives.lin 1 1 (Derives.lin 1 1 (Derives.lin 1 1 hE (Derives.mulv x hL hl))
    (Derives.mulv y hL hl)) (Derives.mulv z hL hl)).congr (fun σ => ?_)
    (by rw [deg_E]; exact hd)
  simp only [E, Lin, Expr.eval]
  generalize σ x = X; generalize σ y = Y; generalize σ z = Z
  revert X Y Z; decide

/-- Bridge, other side: E(y,z) and y_x − y_y give E(x,z) at degree 2, since
E(x,z) = E(y,z) + (y_x + y_y + y_z)·(y_x − y_y). -/
theorem bridge' {d : Nat} {S : List Expr} (x y z : Nat) (hd : 2 ≤ d)
    (hE : Derives d S (E y z)) (hL : Derives d S (Lin x y)) : Derives d S (E x z) := by
  have hl : (Lin x y).deg < d := by rw [deg_Lin]; omega
  refine (Derives.lin 1 1 (Derives.lin 1 1 (Derives.lin 1 1 hE (Derives.mulv x hL hl))
    (Derives.mulv y hL hl)) (Derives.mulv z hL hl)).congr (fun σ => ?_)
    (by rw [deg_E]; exact hd)
  simp only [E, Lin, Expr.eval]
  generalize σ x = X; generalize σ y = Y; generalize σ z = Z
  revert X Y Z; decide

/-! ## Base: K4 -/

/-- A triangle u, v, w: degree 3 derives y_u + y_v + y_w, multiplying E(u,v), E(u,w) and
E(v,w) by y_u + 2·y_w, y_u + 2·y_v and 2·y_u + y_v. -/
theorem triangle {d : Nat} {S : List Expr} (u v w : Nat) (hd : 3 ≤ d)
    (huv : Derives d S (E u v)) (huw : Derives d S (E u w)) (hvw : Derives d S (E v w)) :
    Derives d S (Sum3 u v w) := by
  have hE : ∀ a b : Nat, (E a b).deg < d := fun a b => by rw [deg_E]; omega
  have h1 := Derives.lin 1 2 (Derives.mulv u huv (hE u v)) (Derives.mulv w huv (hE u v))
  have h2 := Derives.lin 1 2 (Derives.mulv u huw (hE u w)) (Derives.mulv v huw (hE u w))
  have h3 := Derives.lin 2 1 (Derives.mulv u hvw (hE v w)) (Derives.mulv v hvw (hE v w))
  refine (Derives.lin 1 1 (Derives.lin 1 1 h1 h2) h3).congr (fun σ => ?_)
    (by rw [deg_Sum3]; omega)
  simp only [E, Lin, Sum3, Expr.eval]
  generalize σ u = U; generalize σ v = V; generalize σ w = W
  revert U V W; decide

/-- K4 minus the edge a–b, with c and w the other two vertices: degree 3 derives y_a − y_b,
as (y_a + y_c + y_w) − (y_b + y_c + y_w). -/
theorem k4_minus_edge {d : Nat} {S : List Expr} (a b c w : Nat) (hd : 3 ≤ d)
    (hac : Derives d S (E a c)) (haw : Derives d S (E a w)) (hcw : Derives d S (E c w))
    (hbc : Derives d S (E b c)) (hbw : Derives d S (E b w)) : Derives d S (Lin a b) := by
  refine (Derives.lin 1 2 (triangle a c w hd hac haw hcw)
    (triangle b c w hd hbc hbw hcw)).congr (fun σ => ?_) (by rw [deg_Lin]; omega)
  simp only [Lin, Sum3, Expr.eval]
  generalize σ a = A; generalize σ b = B; generalize σ c = C; generalize σ w = W
  revert A B C W; decide

/-- K4 on the vertices 0, 1, 2, 3. -/
def k4 : Edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem k4_case (a b c w : Nat)
    (h1 : (a, c) ∈ del k4 (a, b) ∨ (c, a) ∈ del k4 (a, b))
    (h2 : (a, w) ∈ del k4 (a, b) ∨ (w, a) ∈ del k4 (a, b))
    (h3 : (c, w) ∈ del k4 (a, b) ∨ (w, c) ∈ del k4 (a, b))
    (h4 : (b, c) ∈ del k4 (a, b) ∨ (c, b) ∈ del k4 (a, b))
    (h5 : (b, w) ∈ del k4 (a, b) ∨ (w, b) ∈ del k4 (a, b)) :
    Derives 3 (edgeEqs (del k4 (a, b))) (Lin a b) :=
  k4_minus_edge a b c w (Nat.le_refl 3) (ax_edge' (by decide) h1) (ax_edge' (by decide) h2)
    (ax_edge' (by decide) h3) (ax_edge' (by decide) h4) (ax_edge' (by decide) h5)

/-- **Base.** K4 is tight at degree 3. -/
theorem k4_tight : Tight 3 k4 := by
  intro e he
  have : e = (0, 1) ∨ e = (0, 2) ∨ e = (0, 3) ∨ e = (1, 2) ∨ e = (1, 3) ∨ e = (2, 3) := by
    simpa [k4] using he
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact k4_case 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact k4_case 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact k4_case 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact k4_case 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact k4_case 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact k4_case 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Step: Hajós joins -/

/-- The gluing map for the second graph: x₂ goes to x₁, every other vertex v to off + v. -/
def glue (x₁ x₂ off : Nat) (v : Nat) : Nat := if v = x₂ then x₁ else off + v

/-- A vertex map applied to an edge. -/
def emap (ρ : Nat → Nat) (g : Nat × Nat) : Nat × Nat := (ρ g.1, ρ g.2)

/-- The Hajós join of G₁ at the edge x₁–y₁ and G₂ at the edge x₂–y₂: delete both edges, glue
x₂ onto x₁, shift the rest of G₂ above `off`, and add the edge y₁–y₂. -/
def joinEdges (es₁ : Edges) (e₁ : Nat × Nat) (es₂ : Edges) (e₂ : Nat × Nat) (off : Nat) :
    Edges :=
  del es₁ e₁ ++ (del es₂ e₂).map (emap (glue e₁.1 e₂.1 off)) ++
    [(e₁.2, glue e₁.1 e₂.1 off e₂.2)]

theorem mem_join {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat} {f : Nat × Nat} :
    f ∈ joinEdges es₁ (x₁, y₁) es₂ (x₂, y₂) off ↔
      f ∈ del es₁ (x₁, y₁) ∨ f ∈ (del es₂ (x₂, y₂)).map (emap (glue x₁ x₂ off)) ∨
        f = (y₁, glue x₁ x₂ off y₂) := by
  simp only [joinEdges, List.mem_append, List.mem_singleton, or_assoc]

theorem glue_x (x₁ x₂ off : Nat) : glue x₁ x₂ off x₂ = x₁ := by simp [glue]

theorem glue_ne {x₁ x₂ off v : Nat} (h : v ≠ x₂) : glue x₁ x₂ off v = off + v := by
  simp [glue, h]

theorem glue_cases (x₁ x₂ off v : Nat) : glue x₁ x₂ off v = x₁ ∨ off ≤ glue x₁ x₂ off v := by
  unfold glue; split <;> omega

theorem glue_inj {x₁ x₂ off u v : Nat} (hx : x₁ < off)
    (h : glue x₁ x₂ off u = glue x₁ x₂ off v) : u = v := by
  unfold glue at h; split at h <;> split at h <;> omega

/-- The step with the gluing map abstracted to ρ (x₂ ↦ x₁, one-to-one, y₂ and every edge of
G₂ reaching to `off` or above, and nothing landing on y₁). H is the join. -/
theorem join_tight_core {d : Nat} (hd : 2 ≤ d) {es₁ es₂ H : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    {ρ : Nat → Nat} (t₁ : Tight d es₁) (t₂ : Tight d es₂)
    (he₁ : (x₁, y₁) ∈ es₁) (he₂ : (x₂, y₂) ∈ es₂)
    (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hρx : ρ x₂ = x₁) (hρz : off ≤ ρ y₂) (hρy : ∀ v, ρ v ≠ y₁)
    (hρinj : ∀ u v, ρ u = ρ v → u = v) (hρbig : ∀ g ∈ es₂, off ≤ ρ g.1 ∨ off ≤ ρ g.2)
    (memH : ∀ f, f ∈ H ↔ f ∈ del es₁ (x₁, y₁) ∨ f ∈ (del es₂ (x₂, y₂)).map (emap ρ) ∨
      f = (y₁, ρ y₂)) :
    Tight d H := by
  -- The two side derivations: y_x₁ − y_y₁ inside G₁, and y_x₁ − y_z inside the copy of G₂,
  -- where z = ρ y₂.
  have L₁ : Derives d (edgeEqs (del es₁ (x₁, y₁))) (Lin x₁ y₁) := t₁ _ he₁
  have L₂ : Derives d ((edgeEqs (del es₂ (x₂, y₂))).map (Expr.rename ρ)) (Lin x₁ (ρ y₂)) := by
    have h : Derives d ((edgeEqs (del es₂ (x₂, y₂))).map (Expr.rename ρ)) (Lin (ρ x₂) (ρ y₂)) :=
      (t₂ _ he₂).rename ρ
    rwa [hρx] at h
  -- Both still hold in H minus an edge f, as long as f is not one of the edges they use.
  have lift₁ : ∀ f : Nat × Nat, (off ≤ f.1 ∨ off ≤ f.2) →
      Derives d (edgeEqs (del H f)) (Lin x₁ y₁) := by
    intro f hf
    refine L₁.mono (edgeEqs_sub fun g hg => mem_del.2 ⟨(memH g).2 (Or.inl hg), ?_⟩)
    intro heq
    have := hoff g (mem_del.1 hg).1
    rw [heq] at this
    omega
  have lift₂ : ∀ f : Nat × Nat, (∀ g ∈ del es₂ (x₂, y₂), emap ρ g ≠ f) →
      Derives d (edgeEqs (del H f)) (Lin x₁ (ρ y₂)) := by
    intro f hf
    refine L₂.mono fun q hq => ?_
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs_rename hq
    exact mem_edgeEqs.2 ⟨emap ρ g,
      mem_del.2 ⟨(memH _).2 (Or.inr (Or.inl (List.mem_map.2 ⟨g, hg, rfl⟩))), hf g hg⟩, rfl⟩
  -- The new edge y₁–z is still there unless it is the one removed.
  have newE : ∀ f : Nat × Nat, f ≠ (y₁, ρ y₂) → Derives d (edgeEqs (del H f)) (E y₁ (ρ y₂)) :=
    fun f hf => ax_edge (g := (y₁, ρ y₂)) hd
      (mem_del.2 ⟨(memH _).2 (Or.inr (Or.inr rfl)), fun h => hf h.symm⟩)
  intro f hf
  rcases (memH f).1 hf with hf | hf | rfl
  · -- f is an edge of G₁. G₁'s own derivation uses E(x₁, y₁), which the join deleted:
    -- rebuild it from the new edge y₁–z and y_x₁ − y_z (bridge).
    obtain ⟨hf₁, -⟩ := mem_del.1 hf
    have hfo := hoff f hf₁
    refine (t₁ f hf₁).cut fun q hq => ?_
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq
    obtain ⟨hg₁, hgf⟩ := mem_del.1 hg
    by_cases hge : g = (x₁, y₁)
    · subst hge
      refine bridge x₁ y₁ (ρ y₂) hd (newE f ?_) (lift₂ f ?_)
      · intro h
        have : f.2 = ρ y₂ := congrArg Prod.snd h
        omega
      · intro g' hg' h
        have hb := hρbig g' (mem_del.1 hg').1
        have h1 : f.1 = ρ g'.1 := congrArg Prod.fst h.symm
        have h2 : f.2 = ρ g'.2 := congrArg Prod.snd h.symm
        omega
    · exact ax_edge hd (mem_del.2 ⟨(memH g).2 (Or.inl (mem_del.2 ⟨hg₁, hge⟩)), hgf⟩)
  · -- f is an edge of the copy of G₂. Its derivation uses E(x₁, z), which the join deleted:
    -- rebuild it from the new edge y₁–z and y_x₁ − y_y₁ (bridge, other side).
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hk₂, -⟩ := mem_del.1 hk
    have base : Derives d ((edgeEqs (del es₂ k)).map (Expr.rename ρ)) (Lin (ρ k.1) (ρ k.2)) :=
      (t₂ k hk₂).rename ρ
    refine base.cut fun q hq => ?_
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs_rename hq
    obtain ⟨hg₂, hgk⟩ := mem_del.1 hg
    by_cases hge : g = (x₂, y₂)
    · subst hge
      show Derives d _ (E (ρ x₂) (ρ y₂))
      rw [hρx]
      exact bridge' x₁ y₁ (ρ y₂) hd (newE _ fun heq => hρy k.1 (congrArg Prod.fst heq))
        (lift₁ _ (hρbig k hk₂))
    · refine ax_edge (g := emap ρ g) hd (mem_del.2 ⟨(memH _).2 (Or.inr (Or.inl
        (List.mem_map.2 ⟨g, mem_del.2 ⟨hg₂, hge⟩, rfl⟩))), fun heq => hgk ?_⟩)
      exact Prod.ext (hρinj _ _ (congrArg Prod.fst heq)) (hρinj _ _ (congrArg Prod.snd heq))
  · -- f is the new edge y₁–z: y_y₁ − y_z = (y_x₁ − y_z) − (y_x₁ − y_y₁).
    refine (Derives.lin 2 1 (lift₁ (y₁, ρ y₂) (Or.inr hρz))
      (lift₂ (y₁, ρ y₂) fun g _ heq => hρy g.1 (congrArg Prod.fst heq))).congr
      (fun σ => ?_) (by rw [deg_Lin]; omega)
    simp only [Lin, Expr.eval]
    generalize σ x₁ = X; generalize σ y₁ = Y; generalize σ (ρ y₂) = Z
    revert X Y Z; decide

/-- **Step.** The Hajós join of two tight graphs is tight, at any degree d ≥ 2.
Assumptions: x₁–y₁ and x₂–y₂ are edges of the two graphs, every vertex of the first graph is
below `off`, and neither graph has a loop. -/
theorem join_tight {d : Nat} (hd : 2 ≤ d) {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    (t₁ : Tight d es₁) (t₂ : Tight d es₂) (he₁ : (x₁, y₁) ∈ es₁) (he₂ : (x₂, y₂) ∈ es₂)
    (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2) (hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2) :
    Tight d (joinEdges es₁ (x₁, y₁) es₂ (x₂, y₂) off) := by
  have hx₁ : x₁ < off := (hoff _ he₁).1
  have hy₁ : y₁ < off := (hoff _ he₁).2
  have hxy₁ : x₁ ≠ y₁ := hl₁ _ he₁
  have hxy₂ : x₂ ≠ y₂ := hl₂ _ he₂
  refine join_tight_core hd t₁ t₂ he₁ he₂ hoff (ρ := glue x₁ x₂ off) (glue_x x₁ x₂ off) ?_ ?_
    (fun u v h => glue_inj hx₁ h) ?_ (fun f => mem_join)
  · rw [glue_ne (Ne.symm hxy₂)]; omega
  · intro v h
    rcases glue_cases x₁ x₂ off v with h' | h' <;> omega
  · intro g hg
    by_cases h1 : g.1 = x₂
    · have h2 : g.2 ≠ x₂ := fun h2 => hl₂ g hg (h1.trans h2.symm)
      right; rw [glue_ne h2]; omega
    · left; rw [glue_ne h1]; omega

/-- The join has no loops when neither graph does. -/
theorem join_noloops {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ off : Nat}
    (he₁ : (x₁, y₁) ∈ es₁) (hoff : ∀ g ∈ es₁, g.1 < off ∧ g.2 < off)
    (hl₁ : ∀ g ∈ es₁, g.1 ≠ g.2) (hl₂ : ∀ g ∈ es₂, g.1 ≠ g.2) :
    ∀ f ∈ joinEdges es₁ (x₁, y₁) es₂ (x₂, y₂) off, f.1 ≠ f.2 := by
  have hx₁ : x₁ < off := (hoff _ he₁).1
  have hy₁ : y₁ < off := (hoff _ he₁).2
  have hxy₁ : x₁ ≠ y₁ := hl₁ _ he₁
  intro f hf
  rcases mem_join.1 hf with hf | hf | rfl
  · exact hl₁ f (mem_del.1 hf).1
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    intro h
    have h' : glue x₁ x₂ off g.1 = glue x₁ x₂ off g.2 := h
    exact hl₂ g (mem_del.1 hg).1 (glue_inj hx₁ h')
  · show y₁ ≠ glue x₁ x₂ off y₂
    rcases glue_cases x₁ x₂ off y₂ with h | h <;> omega

/-! ## Every graph built by joins -/

/-- One more than the largest vertex. -/
def vbound : Edges → Nat
  | [] => 0
  | g :: es => max (max g.1 g.2 + 1) (vbound es)

theorem lt_vbound {es : Edges} {g : Nat × Nat} (h : g ∈ es) :
    g.1 < vbound es ∧ g.2 < vbound es := by
  induction es with
  | nil => cases h
  | cons g' es ih =>
    simp only [vbound]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- Graphs built from K4 by Hajós joins (merges not included). Each join shifts the second
graph above the first one's vertices. -/
inductive Built : Edges → Prop
  | base : Built k4
  | join {es₁ es₂ : Edges} {x₁ y₁ x₂ y₂ : Nat} :
      Built es₁ → Built es₂ → (x₁, y₁) ∈ es₁ → (x₂, y₂) ∈ es₂ →
      Built (joinEdges es₁ (x₁, y₁) es₂ (x₂, y₂) (vbound es₁))

theorem built_props {es : Edges} (h : Built es) :
    Tight 3 es ∧ (∀ g ∈ es, g.1 ≠ g.2) ∧ ∃ e, e ∈ es := by
  induction h with
  | base => exact ⟨k4_tight, by decide, ⟨(0, 1), by decide⟩⟩
  | join _ _ he₁ he₂ ih₁ ih₂ =>
    exact ⟨join_tight (by decide) ih₁.1 ih₂.1 he₁ he₂ (fun _ hg => lt_vbound hg)
        ih₁.2.1 ih₂.2.1,
      join_noloops he₁ (fun _ hg => lt_vbound hg) ih₁.2.1 ih₂.2.1,
      ⟨_, mem_join.2 (Or.inr (Or.inr rfl))⟩⟩

/-- **Every graph built from K4 by Hajós joins is tight at degree 4.** -/
theorem built_tight {es : Edges} (h : Built es) : Tight 4 es :=
  fun e he => ((built_props h).1 e he).lift (by decide)

/-- Tight, plus one edge: put the edge back and 1 = 0 follows. -/
theorem tight_refutes {d : Nat} {es : Edges} {e : Nat × Nat} (hd : 2 ≤ d) (t : Tight d es)
    (he : e ∈ es) : Derives d (edgeEqs es) (.const 1) :=
  refute_of_edge e.1 e.2 hd (ax_edge hd he)
    ((t e he).mono (edgeEqs_sub fun _ hg => (mem_del.1 hg).1))

/-- **Degree 4 refutes every graph built from K4 by Hajós joins:** it derives 1 = 0 from the
edge equations. -/
theorem built_refuted {es : Edges} (h : Built es) : Derives 4 (edgeEqs es) (.const 1) := by
  obtain ⟨_, _, e, he⟩ := built_props h
  exact tight_refutes (by decide) (built_tight h) he

/-- A refutation means no 3-coloring: at every point some edge has equal endpoint values. -/
theorem no_coloring {d : Nat} {es : Edges} (h : Derives d (edgeEqs es) (.const 1))
    (σ : Nat → Fin 3) : ∃ g ∈ es, σ g.1 = σ g.2 := by
  apply Classical.byContradiction
  intro hno
  have hσ : ∀ q ∈ edgeEqs es, q.eval σ = 0 := by
    intro q hq
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq
    exact (eval_E σ g.1 g.2).2 fun heq => hno ⟨g, hg, heq⟩
  have h1 : (1 : Fin 3) = 0 := h.sound σ hσ
  exact absurd h1 (by decide)

/-! ## The chain that `hajos` runs -/

/-- Level k + 1 joins level k at its newest edge with a fresh K4 at its edge 0–1. The second
component is the newest edge. `Hajos.chain` builds the same graphs, with the vertices
renumbered to 0, 1, 2, …. -/
def chain : Nat → Edges × (Nat × Nat)
  | 0 => (k4, (0, 1))
  | k + 1 =>
    let p := chain k
    (joinEdges p.1 p.2 k4 (0, 1) (vbound p.1), (p.2.2, glue p.2.1 0 (vbound p.1) 1))

theorem chain_built (k : Nat) : Built (chain k).1 ∧ (chain k).2 ∈ (chain k).1 := by
  induction k with
  | zero => exact ⟨.base, by decide⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · exact Built.join (x₁ := (chain k).2.1) (y₁ := (chain k).2.2) ih.1 .base ih.2
        (show ((0 : Nat), (1 : Nat)) ∈ k4 by decide)
    · show ((chain k).2.2, glue (chain k).2.1 0 (vbound (chain k).1) 1) ∈
        joinEdges (chain k).1 ((chain k).2.1, (chain k).2.2) k4 (0, 1) (vbound (chain k).1)
      exact mem_join.2 (Or.inr (Or.inr rfl))

/-- **Every level of the chain**, not just levels 1–10, is refuted at degree 4. -/
theorem chain_refuted (k : Nat) : Derives 4 (edgeEqs (chain k).1) (.const 1) :=
  built_refuted (chain_built k).1

end PCTight
