import PCCore

/-!
# Derivation utilities: substitution and one-degree-cost combination

General-purpose, unconditional lemmas about `Derives`, used by `PCMergeCherry`:

* `drop_hyp` (one choice costs one degree): multiply a derivation that uses a fact p by a
  linear q, line by line. It becomes a derivation without p, one degree higher, as long as q·p
  is derived there.
* `plug` and its lemmas: substituting a linear expression for a variable throughout a
  derivation, preserving degree.
* `fresh`/`fresh_spec`: a vertex that appears nowhere in a given graph and partial coloring.

Nothing in this file is conditional on anything unproven.
-/

namespace PCCollapse

open PCTight PCEdgeRes PCCore

/-! ## One choice costs one degree -/

/-- **One choice costs one degree.** Multiply a derivation that uses the fact p by a linear q,
line by line: it becomes a derivation without p, one degree higher, as long as q·p is derived
there. -/
theorem drop_hyp {d : Nat} {S : List Expr} {p q : Expr} (hq : q.deg ≤ 1)
    (hpq : Derives (d + 1) S (.mul q p)) {f : Expr} (h : Derives d (p :: S) f) :
    Derives (d + 1) S (.mul q f) := by
  induction h with
  | ax hm hd =>
    rcases List.mem_cons.1 hm with he | hm
    · rw [he]; exact hpq
    · exact mulE q _ (Derives.ax hm (by omega)) (by omega)
  | lin a b h1 h2 ih1 ih2 =>
    have d1 := h1.deg_le
    have d2 := h2.deg_le
    refine (Derives.lin a b ih1 ih2).congr (fun σ => ?_) (by simp only [Expr.deg]; omega)
    simp only [Expr.eval]
    grind
  | mulv v _ hl ih =>
    refine (Derives.mulv v ih (by simp only [Expr.deg]; omega)).congr (fun σ => ?_)
      (by simp only [Expr.deg]; omega)
    simp only [Expr.eval]
    grind
  | congr _ hf hd ih =>
    refine ih.congr (fun σ => ?_) (by simp only [Expr.deg]; omega)
    simp only [Expr.eval]
    rw [hf σ]

/-! ## Putting a value back in for a variable -/

/-- Replace the variable z by e. -/
def plug (z : Nat) (e : Expr) : Expr → Expr
  | .const c => .const c
  | .var v => if v = z then e else .var v
  | .add p q => .add (plug z e p) (plug z e q)
  | .mul p q => .mul (plug z e p) (plug z e q)

theorem eval_plug (z : Nat) (e : Expr) (σ : Nat → Fin 3) :
    ∀ f : Expr, (plug z e f).eval σ = f.eval (fun v => if v = z then e.eval σ else σ v)
  | .const _ => rfl
  | .var v => by by_cases h : v = z <;> simp [plug, h, Expr.eval]
  | .add p q => by simp only [plug, Expr.eval, eval_plug z e σ p, eval_plug z e σ q]
  | .mul p q => by simp only [plug, Expr.eval, eval_plug z e σ p, eval_plug z e σ q]

theorem deg_plug {z : Nat} {e : Expr} (he : e.deg ≤ 1) : ∀ f : Expr, (plug z e f).deg ≤ f.deg
  | .const _ => Nat.le_refl _
  | .var v => by by_cases h : v = z <;> simp [plug, h, Expr.deg, he]
  | .add p q => by
    have := deg_plug (z := z) he p
    have := deg_plug (z := z) he q
    simp only [plug, Expr.deg]; omega
  | .mul p q => by
    have := deg_plug (z := z) he p
    have := deg_plug (z := z) he q
    simp only [plug, Expr.deg]; omega

/-- Put a value back in for a variable, in a whole derivation. -/
theorem plug_derives {d : Nat} {S T : List Expr} {z : Nat} {e : Expr} (he : e.deg ≤ 1)
    (hS : ∀ s ∈ S, Derives d T (plug z e s)) {f : Expr} (h : Derives d S f) :
    Derives d T (plug z e f) := by
  induction h with
  | ax hm _ => exact hS _ hm
  | lin a b _ _ ih1 ih2 => exact Derives.lin a b ih1 ih2
  | @mulv g v _ hl ih =>
    have hdg : (plug z e g).deg ≤ g.deg := deg_plug he g
    by_cases hv : v = z
    · have key : plug z e (.mul (.var v) g) = .mul e (plug z e g) := by simp [plug, hv]
      rw [key]
      exact mulE e _ ih (by omega)
    · have key : plug z e (.mul (.var v) g) = .mul (.var v) (plug z e g) := by simp [plug, hv]
      rw [key]
      exact Derives.mulv v ih (by omega)
  | @congr g f' _ hf hd ih =>
    refine ih.congr (fun σ => ?_) (Nat.le_trans (deg_plug he f') hd)
    rw [eval_plug, eval_plug]
    exact hf _

theorem plug_E {z : Nat} {e : Expr} {a b : Nat} (ha : a ≠ z) (hb : b ≠ z) :
    plug z e (E a b) = E a b := by
  simp [plug, E, Lin, ha, hb]

theorem plug_Ref {z : Nat} {e : Expr} {w : Nat} {c : Fin 3} (hw : w ≠ z) (h0 : 0 ≠ z) :
    plug z e (Ref w c) = Ref w c := by
  simp [plug, Ref, Lin, hw, h0]

/-! ## A vertex nobody uses -/

theorem mem_le_sum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | _ :: _, _, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_le_sum h; omega

/-- A vertex that appears nowhere in es, as or v, and isn't vertex 0. -/
def fresh (es : Edges) (as : List (Nat × Fin 3)) (v : Nat) : Nat :=
  v + 1 + (es.map fun g => g.1 + g.2).sum + (as.map fun a => a.1).sum

theorem fresh_spec (es : Edges) (as : List (Nat × Fin 3)) (v : Nat) :
    v ≠ fresh es as v ∧ 0 ≠ fresh es as v ∧
    (∀ g ∈ es, g.1 ≠ fresh es as v ∧ g.2 ≠ fresh es as v) ∧
    (∀ a ∈ as, a.1 ≠ fresh es as v) := by
  refine ⟨by unfold fresh; omega, by unfold fresh; omega, fun g hg => ?_, fun a ha => ?_⟩
  · have := mem_le_sum (List.mem_map.2 ⟨g, hg, rfl⟩ : g.1 + g.2 ∈ es.map fun g => g.1 + g.2)
    unfold fresh
    constructor <;> omega
  · have := mem_le_sum (List.mem_map.2 ⟨a, ha, rfl⟩ : a.1 ∈ as.map fun a => a.1)
    unfold fresh
    omega

/-! ## Small facts -/

theorem refs_cons (a : Nat × Fin 3) (as : List (Nat × Fin 3)) :
    refs (a :: as) = Ref a.1 a.2 :: refs as := rfl

theorem deg_mem {es : Edges} {as : List (Nat × Fin 3)} {s : Expr}
    (hs : s ∈ edgeEqs es ++ refs as) : s.deg ≤ 2 := by
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨g, _, rfl⟩ := mem_edgeEqs.1 hs
    exact Nat.le_of_eq (deg_E _ _)
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
    exact Nat.le_trans (Nat.le_of_eq (deg_Ref _ _)) (by decide)

/-- y_0 + 2: the value of a vertex tied to color 2. -/
def two0 : Expr := .add (.var 0) (.const 2)

theorem deg_two0 : two0.deg ≤ 1 := by decide

/-- The extra factor in the first step's link: 2·y_v + 2·y_0 + 2·y_z + 1. -/
def linkX (v z : Nat) : Expr :=
  .add (.add (.mul (.const 2) (.var v)) (.mul (.const 2) (.var 0)))
    (.add (.mul (.const 2) (.var z)) (.const 1))

/-- With z's value put back in, the edge v–z says "v isn't color 2": (y_v − y_0 − 2)² − 1. -/
theorem eval_neq {v z : Nat} (hvz : v ≠ z) (σ : Nat → Fin 3) :
    (plug z two0 (E v z)).eval σ = (Ref v 2).eval σ * (Ref v 2).eval σ + 2 := by
  rw [eval_plug]
  simp only [Expr.eval, E, Lin, Ref, two0, if_neg hvz, ↓reduceIte]
  generalize σ v = x; generalize σ 0 = o
  revert x o; decide

end PCCollapse
