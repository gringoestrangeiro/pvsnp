import PCLinkCols

/-!
# Edge resolution is sound for the program

Edge resolution derives facts of degree at most 2 over GF(3) from a graph's edge equations:
* `edge`: the edge equation E(a,b) = (y_a − y_b)² − 1 of each edge;
* `lin`: a·p + b·q;
* `congr`: any q of degree ≤ 2 with the same value as p at every point;
* `mulv`: y_v·l for a derived l of degree ≤ 1;
* `square`: A from A·A, for A of degree ≤ 1 (A = A·A·A, since t³ = t in GF(3));
* `unit`: P from A·P, when A·A = (y_c − y_d)² everywhere for an edge c–d;
* `resolve` (edge resolution): P·Q from A·P and B·Q, when (A − B)² = (y_c − y_d)² everywhere for
  an edge c–d. Then A and B can't both be 0, and
    P·Q = (QA)(AP) + (BQ)(AP) + (PB)(BQ) − (PQ)·E(c,d),
  because A² + AB + B² = (A − B)² mod 3.

**`ER.derives`**: every fact edge resolution derives, the rules (`PCTight.Derives`) derive at
degree 4. Each rule is a fixed degree-4 derivation; `mulE` multiplies a derivation by any
polynomial that keeps it within degree 4.

**`er_answerT`**: if edge resolution derives 1 = 0 for a graph with no loops and vertices below
G.n, the program (`PCCertSize.answerT`) answers "no coloring" at degree 4, by the program link
(`PCLink.answerT_complete'`).

This is about the rules. The `eres` test program searches with these rules, but its code is not
proven to follow them.
-/

namespace PCEdgeRes

open PCTight

/-- Edge resolution from the edges es. -/
inductive ER (es : Edges) : Expr → Prop
  | edge {a b : Nat} : (a, b) ∈ es → ER es (E a b)
  | lin {p q : Expr} (a b : Fin 3) : ER es p → ER es q →
      ER es (.add (.mul (.const a) p) (.mul (.const b) q))
  | congr {p q : Expr} : ER es p → (∀ σ, p.eval σ = q.eval σ) → q.deg ≤ 2 → ER es q
  | mulv {l : Expr} (v : Nat) : ER es l → l.deg ≤ 1 → ER es (.mul (.var v) l)
  | square {A : Expr} : ER es (.mul A A) → A.deg ≤ 1 → ER es A
  | unit {c d : Nat} {A P : Expr} : (c, d) ∈ es →
      (∀ σ, A.eval σ * A.eval σ = (Lin c d).eval σ * (Lin c d).eval σ) →
      A.deg ≤ 1 → P.deg ≤ 1 → ER es (.mul A P) → ER es P
  | resolve {c d : Nat} {A B P Q : Expr} : (c, d) ∈ es →
      (∀ σ, (A.eval σ - B.eval σ) * (A.eval σ - B.eval σ) =
        (Lin c d).eval σ * (Lin c d).eval σ) →
      A.deg ≤ 1 → B.deg ≤ 1 → P.deg ≤ 1 → Q.deg ≤ 1 →
      ER es (.mul A P) → ER es (.mul B Q) → ER es (.mul P Q)

/-- Every edge-resolution fact has degree at most 2. -/
theorem ER.deg_le {es : Edges} {p : Expr} (h : ER es p) : p.deg ≤ 2 := by
  induction h with
  | edge _ => exact Nat.le_of_eq (deg_E _ _)
  | lin _ _ _ _ ih1 ih2 => simp only [Expr.deg]; omega
  | congr _ _ hd _ => exact hd
  | mulv _ _ hl _ => simp only [Expr.deg]; omega
  | square _ hA _ => omega
  | unit _ _ _ hP _ _ => omega
  | resolve _ _ _ _ hP hQ _ _ _ _ => simp only [Expr.deg]; omega

/-- Multiply a derivation by any polynomial m, as long as the product stays within degree d. -/
theorem mulE {d : Nat} {S : List Expr} : ∀ (m p : Expr), Derives d S p → p.deg + m.deg ≤ d →
    Derives d S (.mul m p)
  | .const c, p, hp, hd => by
    refine Derives.congr (Derives.lin c 0 hp hp) (fun σ => ?_) ?_
    · simp only [Expr.eval]
      grind
    · simp only [Expr.deg] at hd ⊢
      omega
  | .var v, p, hp, hd => Derives.mulv v hp (by simp only [Expr.deg] at hd; omega)
  | .add m1 m2, p, hp, hd => by
    have h1 := mulE m1 p hp (by simp only [Expr.deg] at hd; omega)
    have h2 := mulE m2 p hp (by simp only [Expr.deg] at hd; omega)
    refine Derives.congr (Derives.lin 1 1 h1 h2) (fun σ => ?_) ?_
    · simp only [Expr.eval]
      grind
    · simp only [Expr.deg] at hd ⊢
      omega
  | .mul m1 m2, p, hp, hd => by
    have h2 := mulE m2 p hp (by simp only [Expr.deg] at hd; omega)
    have h1 := mulE m1 (.mul m2 p) h2 (by simp only [Expr.deg] at hd ⊢; omega)
    refine Derives.congr h1 (fun σ => ?_) ?_
    · simp only [Expr.eval]
      grind
    · simp only [Expr.deg] at hd ⊢
      omega

theorem edge_derives {es : Edges} {c d : Nat} (h : (c, d) ∈ es) :
    Derives 4 (edgeEqs es) (E c d) :=
  Derives.ax (mem_edgeEqs.2 ⟨_, h, rfl⟩) (by rw [deg_E]; omega)

/-- **Edge resolution is sound at degree 4**: whatever it derives, the rules derive at
degree 4. -/
theorem ER.derives {es : Edges} {p : Expr} (h : ER es p) : Derives 4 (edgeEqs es) p := by
  induction h with
  | edge hab => exact edge_derives hab
  | lin a b _ _ ih1 ih2 => exact Derives.lin a b ih1 ih2
  | congr _ hf hd ih => exact Derives.congr ih hf (by omega)
  | mulv v _ hl ih => exact Derives.mulv v ih (by omega)
  | @square A _ hA ih =>
    -- A = A·(A·A)
    have h3 := mulE A (.mul A A) ih (by simp only [Expr.deg]; omega)
    refine Derives.congr h3 (fun σ => ?_) (by omega)
    simp only [Expr.eval]
    generalize A.eval σ = a
    revert a
    decide
  | @unit c d A P hcd hAA hA hP _ ih =>
    -- P = A·(A·P) − P·E(c,d), as A·A = L·L and E = L·L − 1
    have h1 := mulE A (.mul A P) ih (by simp only [Expr.deg]; omega)
    have h2 := mulE P (E c d) (edge_derives hcd) (by rw [deg_E]; omega)
    refine Derives.congr (Derives.lin 1 2 h1 h2) (fun σ => ?_) (by omega)
    have hs := hAA σ
    simp only [Expr.eval, E, Lin] at hs ⊢
    generalize σ c + 2 * σ d = l at hs ⊢
    generalize A.eval σ = a at hs ⊢
    generalize P.eval σ = p
    revert a p l
    decide
  | @resolve c d A B P Q hcd hAB hA hB hP hQ _ _ ihAP ihBQ =>
    -- P·Q = (QA)(AP) + (BQ)(AP) + (PB)(BQ) − (PQ)·E(c,d)
    have x1 := mulE (.mul Q A) (.mul A P) ihAP (by simp only [Expr.deg]; omega)
    have x2 := mulE (.mul B Q) (.mul A P) ihAP (by simp only [Expr.deg]; omega)
    have x3 := mulE (.mul P B) (.mul B Q) ihBQ (by simp only [Expr.deg]; omega)
    have x4 := mulE (.mul P Q) (E c d) (edge_derives hcd)
      (by rw [deg_E]; simp only [Expr.deg]; omega)
    have y := Derives.lin 1 2 (Derives.lin 1 1 (Derives.lin 1 1 x1 x2) x3) x4
    refine Derives.congr y (fun σ => ?_) (by simp only [Expr.deg]; omega)
    have hs := hAB σ
    simp only [Expr.eval, E, Lin] at hs ⊢
    generalize σ c + 2 * σ d = l at hs ⊢
    generalize A.eval σ = a at hs ⊢
    generalize B.eval σ = b at hs ⊢
    generalize P.eval σ = p
    generalize Q.eval σ = q
    revert a b p q l
    decide

/-- **Edge resolution refutes ⇒ the program refutes.** If edge resolution derives 1 = 0 from
the edge equations of a graph with no loops and vertices below G.n, the program answers
"no coloring" at degree 4. -/
theorem er_answerT (G : Integrator.Graph)
    (hloop : ∀ e ∈ G.edges.toList, e.1 ≠ e.2)
    (hvert : ∀ e ∈ G.edges.toList, e.1 < G.n ∧ e.2 < G.n)
    (h : ER G.edges.toList (.const 1)) : PCCertSize.answerT G 4 = true :=
  PCLink.answerT_complete' G 4 (by decide) hloop hvert (ER.derives h)

/-- And edge resolution is sound on its own: a derived fact is 0 at every coloring. -/
theorem ER.sound {es : Edges} {p : Expr} (h : ER es p) (σ : Nat → Fin 3)
    (hσ : ∀ g ∈ es, σ g.1 ≠ σ g.2) : p.eval σ = 0 :=
  Derives.sound (ER.derives h) σ (fun q hq => by
    obtain ⟨g, hg, rfl⟩ := mem_edgeEqs.1 hq
    exact (eval_E σ g.1 g.2).2 (hσ g hg))

end PCEdgeRes
