import PCCert

/-!
# The closed-loop checker's work is polynomial in the certificate

This file adds nothing to the closed loop or to its checker (`PCCert.lean`). It follows
the checker's own run (`PCCert.run`) and counts its work.

## Cost model

One unit is one operation of the checker on one line or one column: look up a line, a
column or an edge, add two forms, scale a form, or test one column's coefficient. With C
columns, per step:

* `edge e`: 6 (the edge, three column lookups, two additions);
* `mul v i`: 4·C + 4 (the line; then for each column, test its coefficient and, when it is
  not 0, multiply the monomial by y_v, look up its column and add it in; then the right side);
* `comb b ts`: 3·|ts| + 1 (the base; then for each term, look up its line, scale it, add it).

A unit itself costs time linear in C (a form is two C-bit numbers) and in d (a monomial has
at most d factors).

## Result

`checkWork_le`: for every graph and every certificate of size T (`csize`: its steps plus
the terms of its `comb` steps), checking it costs at most (T + 1) · (4·C + 6) units, where C
is the number of columns: the monomials of degree 1 to d in the n vertices. For a fixed
degree d, C grows like n^d, so this is polynomial in T and n.

This bounds the checker's work in terms of the certificate. How large a certificate the
certifying loop writes is argued in the README (each new pivot has a new leading column, so
there are at most C of them; each one below degree d is multiplied by n unknowns; each
reduction cancels one leading column at a time), not proven here: `PCCert.certify` is a
`partial` loop, which Lean can't reason about.
-/

namespace PCCertCost

open PCCert

/-- The size of one step: 1, plus the terms of a `comb`. -/
def stepSize : Step → Nat
  | .comb _ ts => 1 + ts.length
  | _ => 1

/-- The units for one step, with C columns. -/
def stepUnits (C : Nat) : Step → Nat
  | .edge _ => 6
  | .mul _ _ => 4 * C + 4
  | .comb _ ts => 3 * ts.length + 1

/-- The size of a certificate. -/
def csize : List Step → Nat
  | [] => 0
  | s :: rest => stepSize s + csize rest

/-- The checker's work on a certificate: the units of every step it runs (it stops at the
first step that fails). -/
def work (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat) :
    List Step → Array Line → Nat
  | [], _ => 0
  | s :: rest, lines =>
    stepUnits cols.size s +
      match stepLine G cols idx lines s with
      | some L => work G cols idx rest (lines.push L)
      | none => 0

/-- The work of `PCCert.check`: every step, plus the final comparison. -/
def checkWork (G : Integrator.Graph) (d : Nat) (cert : List Step) : Nat :=
  let cols := columns G.n d
  work G cols (indexOf cols) cert #[] + 1

theorem stepUnits_le (C : Nat) (s : Step) : stepUnits C s ≤ stepSize s * (4 * C + 6) := by
  cases s with
  | edge e => simp only [stepUnits, stepSize]; omega
  | mul v i => simp only [stepUnits, stepSize]; omega
  | comb b ts =>
    simp only [stepUnits, stepSize]
    have h : (1 + ts.length) * 6 ≤ (1 + ts.length) * (4 * C + 6) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem work_le (G : Integrator.Graph) (cols : Array Integrator.Mono) (idx : Std.HashMap Integrator.Mono Nat) :
    ∀ (cert : List Step) (lines : Array Line), work G cols idx cert lines ≤ csize cert * (4 * cols.size + 6) := by
  intro cert
  induction cert with
  | nil => intro lines; simp [work, csize]
  | cons s rest ih =>
    intro lines
    simp only [work, csize, Nat.add_mul]
    have hs := stepUnits_le cols.size s
    split
    · rename_i L _
      have := ih (lines.push L)
      omega
    · omega

/-- **The checker's work is polynomial in the certificate**: at most (T + 1)·(4·C + 6) units
for a certificate of size T and C columns. -/
theorem checkWork_le (G : Integrator.Graph) (d : Nat) (cert : List Step) :
    checkWork G d cert ≤ (csize cert + 1) * (4 * (columns G.n d).size + 6) := by
  unfold checkWork
  simp only
  have := work_le G (columns G.n d) (indexOf (columns G.n d)) cert #[]
  rw [Nat.add_mul, Nat.one_mul]
  omega

end PCCertCost
