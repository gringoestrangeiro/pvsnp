import Integrator
import Cert

/-!
# Certificates for the closed loop, and a proof that checking them is sound

The closed loop (`Integrator.pcRefutes`) proves "no coloring" by deriving 0 = 1 from the
edge equations y_u² + y_u·y_v + y_v² = 1 (mod 3). Here it writes down every step it takes,
and a small checker replays them. Three kinds of step, each producing one new line:

* `edge e`: the equation of edge e;
* `mul v i`: line i multiplied by the unknown y_v (with y³ = y);
* `comb b ts`: line b plus c·(line j) for each (c, j) in ts.

A line is a mod-3 equation over the columns (monomials of degree at most d). The checker
accepts when the last line reads 0 = r with r ≠ 0 (mod 3).

`check_sound`: for every graph, if the checker accepts a certificate, the graph has no
3-coloring. The idea: give each vertex its color as a value mod 3; every edge equation
then holds, every step keeps every line true, and 0 = r with r ≠ 0 can't be true.

`answer_sound`: the certifying closed loop answers "no coloring" only after its
certificate passes the checker, so that answer is sound for every graph.

Nothing in `Integrator.lean`, `Cert.lean` or the solver is changed: this file only uses
them (`Cert.add3`, `Cert.add3_bit`, `Cert.coef3`, `Cert.Disj`, `Integrator.monoMul`, …).
-/

namespace PCCert

open Integrator (Graph Mono monoMul)

/-! ## Meaning -/

/-- A monomial's value at y: the product of y_v ^ e over its pairs. -/
def monoVal (y : Nat → Nat) : Mono → Nat
  | [] => 1
  | (v, e) :: m => y v ^ e * monoVal y m

/-- Value of column k. -/
def colVal (y : Nat → Nat) (cols : Array Mono) (k : Nat) : Nat := monoVal y ((cols[k]?).getD [])

/-- Σ over columns k < n of (mod-3 coefficient of k) · w k. -/
def semW (w : Nat → Nat) (p q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Cert.coef3 p q k * w k + semW w p q k

/-- A pair of bitsets: coefficient 1 on the bits of the first, 2 on the bits of the second. -/
abbrev Form := Nat × Nat

def formSem (y : Nat → Nat) (cols : Array Mono) (f : Form) : Nat := semW (colVal y cols) f.1 f.2 cols.size

/-- A line: the form's value is r (mod 3). -/
structure Line where
  p : Nat
  q : Nat
  r : Nat
deriving Inhabited, Repr

/-- The line is true at y, and its bitsets are disjoint. -/
def Line.ok (y : Nat → Nat) (cols : Array Mono) (L : Line) : Prop :=
  formSem y cols (L.p, L.q) % 3 = L.r % 3 ∧ Cert.Disj L.p L.q cols.size

/-- A graph is 3-colorable: some value below 3 per vertex differs across every edge. -/
def Colorable (G : Graph) : Prop :=
  ∃ y : Nat → Nat, (∀ v, y v < 3) ∧ ∀ e ∈ G.edges.toList, y e.1 ≠ y e.2

/-! ## Operations on forms -/

def addF (f g : Form) : Form := Cert.add3 f.1 f.2 g.1 g.2
def dblF (f : Form) : Form := (f.2, f.1)
def unitF (j : Nat) : Form := (2 ^ j, 0)
def scaleF (c : Nat) (f : Form) : Form := if c % 3 = 1 then f else if c % 3 = 2 then dblF f else (0, 0)

/-! ## The checker -/

/-- A monomial's column, looked up in `idx` and confirmed against `cols`. -/
def findCol (cols : Array Mono) (idx : Std.HashMap Mono Nat) (m : Mono) : Option Nat :=
  match idx.get? m with
  | some j => if cols[j]? == some m then some j else none
  | none => none

/-- The equation of edge e: y_u² + y_u·y_v + y_v² = 1. -/
def edgeLine (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) (e : Nat) : Option Line := do
  let (a, b) ← G.edges[e]?
  let u := min a b
  let v := max a b
  let j1 ← findCol cols idx [(u, 2)]
  let j2 ← findCol cols idx [(u, 1), (v, 1)]
  let j3 ← findCol cols idx [(v, 2)]
  if j1 < cols.size ∧ j2 < cols.size ∧ j3 < cols.size then
    let f := addF (addF (unitF j1) (unitF j2)) (unitF j3)
    pure ⟨f.1, f.2, 1⟩
  else none

/-- y_v times the form of L, over its columns below k. -/
def mulForm (cols : Array Mono) (idx : Std.HashMap Mono Nat) (v : Nat) (L : Line) : Nat → Option Form
  | 0 => some (0, 0)
  | k + 1 => do
    let acc ← mulForm cols idx v L k
    let c := Cert.coef3 L.p L.q k % 3
    if c = 0 then pure acc else
      let j ← findCol cols idx (monoMul [(v, 1)] ((cols[k]?).getD []))
      if j < cols.size ∧ k < cols.size then pure (addF acc (scaleF c (unitF j))) else none

/-- y_v · (L's form − r) = 0. -/
def mulLine (cols : Array Mono) (idx : Std.HashMap Mono Nat) (v : Nat) (L : Line) : Option Line := do
  let f ← mulForm cols idx v L cols.size
  if L.r % 3 = 0 then pure ⟨f.1, f.2, 0⟩ else
    let j0 ← findCol cols idx [(v, 1)]
    if j0 < cols.size then
      let g := addF f (scaleF (3 - L.r % 3) (unitF j0))
      pure ⟨g.1, g.2, 0⟩
    else none

/-- base + Σ c·(line j). -/
def combAux (lines : Array Line) : List (Nat × Nat) → Form → Nat → Option Line
  | [], f, r => some ⟨f.1, f.2, r % 3⟩
  | (c, j) :: rest, f, r => do
    let L ← lines[j]?
    combAux lines rest (addF f (scaleF c (L.p, L.q))) (r + c * L.r)

def combLine (lines : Array Line) (base : Nat) (terms : List (Nat × Nat)) : Option Line := do
  let B ← lines[base]?
  combAux lines terms (B.p, B.q) B.r

inductive Step where
  | edge (e : Nat)
  | mul (v i : Nat)
  | comb (base : Nat) (terms : List (Nat × Nat))
deriving Repr, Inhabited

def stepLine (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) (lines : Array Line) : Step → Option Line
  | .edge e => edgeLine G cols idx e
  | .mul v i => do
    let L ← lines[i]?
    mulLine cols idx v L
  | .comb b ts => combLine lines b ts

def run (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) : List Step → Array Line → Option (Array Line)
  | [], lines => some lines
  | s :: rest, lines => do
    let L ← stepLine G cols idx lines s
    run G cols idx rest (lines.push L)

/-- The columns: every monomial of degree 1 to d in the vertices, in order of degree. -/
def columns (n d : Nat) : Array Mono :=
  ((Integrator.monosUpTo n d).filter (!·.isEmpty)).qsort (fun a b => Integrator.monoDeg a < Integrator.monoDeg b)

def indexOf (cols : Array Mono) : Std.HashMap Mono Nat := Id.run do
  let mut idx : Std.HashMap Mono Nat := {}
  for i in [0:cols.size] do
    idx := idx.insert cols[i]! i
  return idx

/-- Accept when the certificate's last line reads 0 = r with r ≠ 0 (mod 3). -/
def check (G : Graph) (d : Nat) (cert : List Step) : Bool :=
  let cols := columns G.n d
  match run G cols (indexOf cols) cert #[] with
  | some lines =>
    match lines[lines.size - 1]? with
    | some L => L.p == 0 && L.q == 0 && L.r % 3 != 0
    | none => false
  | none => false

/-! ## Arithmetic lemmas -/

theorem two_pow_mod3 (k : Nat) : 2 ^ (2 * k + 1) % 3 = 2 ∧ 2 ^ (2 * k + 2) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 1) * 4 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.pow_add]
    have h2 : 2 ^ (2 * (k + 1) + 2) = 2 ^ (2 * k + 2) * 4 := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.pow_add]
    rw [h1, h2, Nat.mul_mod, ih.1, Nat.mul_mod (2 ^ (2 * k + 2)), ih.2]
    exact ⟨rfl, rfl⟩

/-- y³ = y for a value mod 3, so exponents of 1 and above repeat with period 2. -/
theorem pow_red (y e : Nat) (hy : y < 3) (he : 1 ≤ e) : y ^ e % 3 = y ^ ((e - 1) % 2 + 1) % 3 := by
  rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl | rfl | rfl
  · rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
  · simp
  · rcases Nat.mod_two_eq_zero_or_one e with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 2 := ⟨e / 2 - 1, by omega⟩
      rw [(two_pow_mod3 k).2, show (2 * k + 2 - 1) % 2 + 1 = 2 by omega]
    · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      rw [(two_pow_mod3 k).1, show (2 * k + 1 - 1) % 2 + 1 = 1 by omega]

/-- Multiplying monomials multiplies their values (mod 3). -/
theorem monoVal_mul (y : Nat → Nat) (hy : ∀ v, y v < 3) (s t : Mono) :
    monoVal y (monoMul s t) % 3 = (monoVal y s * monoVal y t) % 3 := by
  induction s, t using Integrator.monoMul.induct with
  | case1 t => simp [Integrator.monoMul, monoVal]
  | case2 s hs =>
    cases s with
    | nil => exact absurd rfl hs
    | cons x xs => simp [Integrator.monoMul, monoVal]
  | case3 v a s w b t hvw ih =>
    simp only [Integrator.monoMul, if_pos hvw, monoVal]
    rw [Nat.mul_mod, ih, ← Nat.mul_mod]
    simp only [monoVal, Nat.mul_assoc]
  | case4 v a s w b t hvw hwv ih =>
    simp only [Integrator.monoMul, if_neg hvw, if_pos hwv, monoVal]
    rw [Nat.mul_mod, ih, ← Nat.mul_mod]
    simp only [monoVal]
    rw [Nat.mul_left_comm]
  | case5 v a s w b t hvw hwv ih =>
    have hw : w = v := by omega
    subst hw
    simp only [Integrator.monoMul, if_neg hvw, monoVal]
    have hred : y w ^ (if a + b ≥ 3 then (a + b - 1) % 2 + 1 else a + b) % 3 = y w ^ (a + b) % 3 := by
      split
      · exact (pow_red (y w) (a + b) (hy w) (by omega)).symm
      · rfl
    rw [Nat.mul_mod, hred, ih, ← Nat.mul_mod, Nat.pow_add]
    -- y^a * y^b * (S * T) = y^a * S * (y^b * T)
    rw [Nat.mul_assoc, Nat.mul_left_comm (y w ^ b), ← Nat.mul_assoc, ← Nat.mul_assoc]

theorem semW_add3 (w : Nat → Nat) (p1 q1 p2 q2 n : Nat) (h1 : Cert.Disj p1 q1 n) (h2 : Cert.Disj p2 q2 n) :
    semW w (Cert.add3 p1 q1 p2 q2).1 (Cert.add3 p1 q1 p2 q2).2 n % 3 = (semW w p1 q1 n + semW w p2 q2 n) % 3 ∧
    Cert.Disj (Cert.add3 p1 q1 p2 q2).1 (Cert.add3 p1 q1 p2 q2).2 n := by
  induction n with
  | zero => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ k ih =>
    have h1' : Cert.Disj p1 q1 k := fun j hj => h1 j (Nat.lt_succ_of_lt hj)
    have h2' : Cert.Disj p2 q2 k := fun j hj => h2 j (Nat.lt_succ_of_lt hj)
    obtain ⟨ihs, ihd⟩ := ih h1' h2'
    obtain ⟨hb, hd⟩ := Cert.add3_bit p1 q1 p2 q2 k (h1 k (Nat.lt_succ_self k)) (h2 k (Nat.lt_succ_self k))
    refine ⟨?_, ?_⟩
    · simp only [semW]
      have hm : (Cert.coef3 (Cert.add3 p1 q1 p2 q2).1 (Cert.add3 p1 q1 p2 q2).2 k * w k) % 3
          = (Cert.coef3 p1 q1 k * w k + Cert.coef3 p2 q2 k * w k) % 3 := by
        rw [Nat.mul_mod, hb, ← Nat.mul_mod, Nat.add_mul]
      generalize Cert.coef3 (Cert.add3 p1 q1 p2 q2).1 (Cert.add3 p1 q1 p2 q2).2 k * w k = A at hm ⊢
      generalize Cert.coef3 p1 q1 k * w k = B at hm ⊢
      generalize Cert.coef3 p2 q2 k * w k = C at hm ⊢
      omega
    · intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hd
      · exact ihd j (by omega)

theorem semW_swap (w : Nat → Nat) (p q n : Nat) : semW w q p n % 3 = (2 * semW w p q n) % 3 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [semW, Cert.coef3]
    cases p.testBit k <;> cases q.testBit k <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem semW_zero (w : Nat → Nat) (n : Nat) : semW w 0 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [semW, Cert.coef3, ih]

theorem semW_unit (w : Nat → Nat) (j n : Nat) : semW w (2 ^ j) 0 n = if j < n then w j else 0 := by
  induction n with
  | zero => simp [semW]
  | succ k ih =>
    simp only [semW, Cert.coef3, Nat.testBit_two_pow, Nat.zero_testBit, ih]
    by_cases hj : j = k
    · subst hj; simp
    · have hlt : (j < k + 1) ↔ (j < k) := by omega
      simp [hj, hlt]

theorem disj_zero (n : Nat) : Cert.Disj 0 0 n := fun _ _ => by simp

theorem disj_unit (j n : Nat) : Cert.Disj (2 ^ j) 0 n := fun _ _ => by simp

theorem disj_swap {p q n : Nat} (h : Cert.Disj p q n) : Cert.Disj q p n := fun k hk => by
  rw [Nat.and_comm]; exact h k hk

/-! ## Forms -/

theorem formSem_add (y : Nat → Nat) (cols : Array Mono) (f g : Form)
    (hf : Cert.Disj f.1 f.2 cols.size) (hg : Cert.Disj g.1 g.2 cols.size) :
    formSem y cols (addF f g) % 3 = (formSem y cols f + formSem y cols g) % 3 ∧
    Cert.Disj (addF f g).1 (addF f g).2 cols.size :=
  semW_add3 _ _ _ _ _ _ hf hg

theorem formSem_scale (y : Nat → Nat) (cols : Array Mono) (c : Nat) (f : Form) (hf : Cert.Disj f.1 f.2 cols.size) :
    formSem y cols (scaleF c f) % 3 = (c * formSem y cols f) % 3 ∧ Cert.Disj (scaleF c f).1 (scaleF c f).2 cols.size := by
  unfold scaleF
  split
  · refine ⟨?_, hf⟩
    rename_i h
    rw [Nat.mul_mod, h]; simp
  · split
    · rename_i _ h
      refine ⟨?_, disj_swap hf⟩
      show semW _ f.2 f.1 _ % 3 = _
      rw [semW_swap, Nat.mul_mod c, h]
      unfold formSem; omega
    · rename_i h1 h2
      refine ⟨?_, disj_zero _⟩
      show semW _ 0 0 _ % 3 = _
      rw [semW_zero, Nat.mul_mod, show c % 3 = 0 by omega]; simp

theorem formSem_unit (y : Nat → Nat) (cols : Array Mono) (j : Nat) (hj : j < cols.size) :
    formSem y cols (unitF j) = colVal y cols j := by
  unfold formSem unitF
  rw [semW_unit, if_pos hj]

theorem findCol_spec {cols : Array Mono} {idx : Std.HashMap Mono Nat} {m : Mono} {j : Nat}
    (h : findCol cols idx m = some j) : cols[j]? = some m := by
  unfold findCol at h
  split at h
  · split at h
    · rename_i j' _ hc
      cases h
      exact beq_iff_eq.mp hc
    · cases h
  · cases h

theorem colVal_of {y : Nat → Nat} {cols : Array Mono} {j : Nat} {m : Mono} (h : cols[j]? = some m) :
    colVal y cols j = monoVal y m := by
  simp [colVal, h]

/-! ## Each step keeps every line true -/

theorem edge_val (a b : Nat) (ha : a < 3) (hb : b < 3) (hne : a ≠ b) :
    (a ^ 2 * 1 + a ^ 1 * (b ^ 1 * 1) + b ^ 2 * 1) % 3 = 1 := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl <;> simp_all

theorem edgeLine_sound (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) (y : Nat → Nat)
    (hy : ∀ v, y v < 3) (hcol : ∀ e ∈ G.edges.toList, y e.1 ≠ y e.2) (e : Nat) (L : Line)
    (h : edgeLine G cols idx e = some L) : L.ok y cols := by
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
        have hab : y a ≠ y b := hcol (a, b) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? he))
        have hne : y (min a b) ≠ y (max a b) := by
          rcases Nat.le_total a b with hle | hle
          · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hab
          · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; exact fun x => hab x.symm
        have u1 := formSem_unit y cols j1 hl1
        have u2 := formSem_unit y cols j2 hl2
        have u3 := formSem_unit y cols j3 hl3
        rw [colVal_of (findCol_spec h1)] at u1
        rw [colVal_of (findCol_spec h2)] at u2
        rw [colVal_of (findCol_spec h3)] at u3
        obtain ⟨s12, d12⟩ := formSem_add y cols (unitF j1) (unitF j2) (disj_unit _ _) (disj_unit _ _)
        obtain ⟨s123, d123⟩ := formSem_add y cols (addF (unitF j1) (unitF j2)) (unitF j3) d12 (disj_unit _ _)
        refine ⟨?_, d123⟩
        show formSem y cols (addF (addF (unitF j1) (unitF j2)) (unitF j3)) % 3 = 1 % 3
        rw [s123, Nat.add_mod, s12, u1, u2, u3]
        simp only [monoVal]
        have := edge_val (y (min a b)) (y (max a b)) (hy _) (hy _) hne
        omega
      · cases h
    | none, _, _ => rw [h1] at h; cases h
    | some _, none, _ => rw [h1, h2] at h; cases h
    | some _, some _, none => rw [h1, h2, h3] at h; cases h

theorem mulForm_sound (cols : Array Mono) (idx : Std.HashMap Mono Nat) (v : Nat) (L : Line) (y : Nat → Nat)
    (hy : ∀ x, y x < 3) :
    ∀ k f, mulForm cols idx v L k = some f →
      formSem y cols f % 3 = (y v * semW (colVal y cols) L.p L.q k) % 3 ∧ Cert.Disj f.1 f.2 cols.size := by
  intro k
  induction k with
  | zero =>
    intro f h
    simp only [mulForm] at h
    cases h
    refine ⟨?_, disj_zero _⟩
    show semW _ 0 0 _ % 3 = _
    rw [semW_zero]; simp [semW]
  | succ k ih =>
    intro f h
    simp only [mulForm, Option.bind_eq_bind] at h
    match hacc : mulForm cols idx v L k with
    | none => rw [hacc] at h; cases h
    | some acc =>
      rw [hacc] at h
      simp only [Option.bind_some] at h
      obtain ⟨sacc, dacc⟩ := ih acc hacc
      split at h
      · rename_i hc0
        cases h
        refine ⟨?_, dacc⟩
        rw [sacc]
        simp only [semW]
        have hz : (Cert.coef3 L.p L.q k * colVal y cols k) % 3 = 0 := by
          rw [Nat.mul_mod, hc0]; simp
        rw [Nat.mul_add, Nat.add_mod, Nat.mul_mod (y v) (Cert.coef3 L.p L.q k * colVal y cols k), hz]
        simp
      · rename_i hc0
        match hj : findCol cols idx (monoMul [(v, 1)] ((cols[k]?).getD [])) with
        | none => rw [hj] at h; cases h
        | some j =>
          rw [hj] at h
          simp only [Option.bind_some] at h
          split at h
          · rename_i hlt
            obtain ⟨hjs, hks⟩ := hlt
            cases h
            obtain ⟨ssc, dsc⟩ := formSem_scale y cols (Cert.coef3 L.p L.q k % 3) (unitF j) (disj_unit _ _)
            obtain ⟨sadd, dadd⟩ := formSem_add y cols acc _ dacc dsc
            refine ⟨?_, dadd⟩
            rw [sadd, Nat.add_mod, sacc, ssc, formSem_unit y cols j hjs, colVal_of (findCol_spec hj)]
            -- the column of y_v · m is worth y_v · (value of column k)
            have hmv := monoVal_mul y hy [(v, 1)] ((cols[k]?).getD [])
            have hk : monoVal y ((cols[k]?).getD []) = colVal y cols k := rfl
            rw [hk] at hmv
            simp only [monoVal, Nat.pow_one, Nat.mul_one] at hmv
            simp only [semW]
            generalize Cert.coef3 L.p L.q k = C at *
            generalize colVal y cols k = X at *
            generalize monoVal y (monoMul [(v, 1)] ((cols[k]?).getD [])) = Z at *
            generalize semW (colVal y cols) L.p L.q k = S at *
            generalize y v = V at *
            -- goal: ((V * S) % 3 + (C % 3 * Z) % 3) % 3 = (V * (C * X + S)) % 3, with Z % 3 = (V * X) % 3
            have e1 : (C % 3 * Z) % 3 = (C * (V * X)) % 3 := by
              rw [Nat.mul_mod, Nat.mod_mod, hmv, ← Nat.mul_mod]
            rw [e1, Nat.mul_add, Nat.mul_left_comm V C X]
            generalize C * (V * X) = A at *
            generalize V * S = B at *
            omega
          · cases h

theorem mulLine_sound (cols : Array Mono) (idx : Std.HashMap Mono Nat) (v : Nat) (L : Line) (y : Nat → Nat)
    (hy : ∀ x, y x < 3) (hL : L.ok y cols) (M : Line) (h : mulLine cols idx v L = some M) : M.ok y cols := by
  unfold mulLine at h
  simp only [Option.bind_eq_bind] at h
  match hf : mulForm cols idx v L cols.size with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    obtain ⟨sf, df⟩ := mulForm_sound cols idx v L y hy cols.size f hf
    have hLs : semW (colVal y cols) L.p L.q cols.size % 3 = L.r % 3 := hL.1
    split at h
    · rename_i hr
      cases h
      refine ⟨?_, df⟩
      show formSem y cols f % 3 = 0 % 3
      rw [sf, Nat.mul_mod, hLs, hr]; simp
    · rename_i hr
      match hj0 : findCol cols idx [(v, 1)] with
      | none => rw [hj0] at h; cases h
      | some j0 =>
        rw [hj0] at h
        simp only [Option.bind_some] at h
        split at h
        · rename_i hj
          cases h
          obtain ⟨ssc, dsc⟩ := formSem_scale y cols (3 - L.r % 3) (unitF j0) (disj_unit _ _)
          obtain ⟨sadd, dadd⟩ := formSem_add y cols f _ df dsc
          refine ⟨?_, dadd⟩
          show formSem y cols (addF f (scaleF (3 - L.r % 3) (unitF j0))) % 3 = 0 % 3
          rw [sadd, Nat.add_mod, sf, ssc, formSem_unit y cols j0 hj, colVal_of (findCol_spec hj0)]
          simp only [monoVal, Nat.pow_one, Nat.mul_one]
          generalize semW (colVal y cols) L.p L.q cols.size = S at *
          generalize y v = V at *
          generalize L.r = r at *
          -- (V * S) % 3 with S % 3 = r % 3, plus ((3 - r % 3) * V) % 3: together 3 * V ≡ 0
          have e1 : (V * S) % 3 = (V * (r % 3)) % 3 := by rw [Nat.mul_mod, hLs, Nat.mul_mod V (r % 3), Nat.mod_mod]
          rw [e1]
          have hr3 : r % 3 < 3 := Nat.mod_lt _ (by omega)
          generalize hR : r % 3 = R at *
          rcases (show R = 0 ∨ R = 1 ∨ R = 2 by omega) with rfl | rfl | rfl
          · exact absurd rfl hr
          · simp only [Nat.mul_one, show 3 - 1 = 2 by rfl]; omega
          · simp only [show 3 - 2 = 1 by rfl, Nat.one_mul]; omega
        · cases h

theorem combAux_sound (lines : Array Line) (y : Nat → Nat) (cols : Array Mono)
    (hl : ∀ (i : Nat) (L : Line), lines[i]? = some L → L.ok y cols) :
    ∀ (ts : List (Nat × Nat)) (f : Form) (r : Nat) (M : Line),
      formSem y cols f % 3 = r % 3 → Cert.Disj f.1 f.2 cols.size →
      combAux lines ts f r = some M → M.ok y cols := by
  intro ts
  induction ts with
  | nil =>
    intro f r M hs hd h
    simp only [combAux] at h
    cases h
    exact ⟨by show formSem y cols f % 3 = r % 3 % 3; rw [Nat.mod_mod]; exact hs, hd⟩
  | cons t rest ih =>
    intro f r M hs hd h
    obtain ⟨c, j⟩ := t
    simp only [combAux, Option.bind_eq_bind] at h
    match hj : lines[j]? with
    | none => rw [hj] at h; cases h
    | some L =>
      rw [hj] at h
      simp only [Option.bind_some] at h
      obtain ⟨hLs, hLd⟩ := hl j L hj
      obtain ⟨ssc, dsc⟩ := formSem_scale y cols c (L.p, L.q) hLd
      obtain ⟨sadd, dadd⟩ := formSem_add y cols f _ hd dsc
      refine ih _ _ M ?_ dadd h
      rw [sadd, Nat.add_mod, hs, ssc]
      have e1 : (c * formSem y cols (L.p, L.q)) % 3 = (c * L.r) % 3 := by
        rw [Nat.mul_mod, hLs, ← Nat.mul_mod]
      rw [e1, ← Nat.add_mod]

theorem stepLine_sound (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) (y : Nat → Nat)
    (hy : ∀ v, y v < 3) (hcol : ∀ e ∈ G.edges.toList, y e.1 ≠ y e.2) (lines : Array Line)
    (hl : ∀ (i : Nat) (L : Line), lines[i]? = some L → L.ok y cols) (s : Step) (L : Line)
    (h : stepLine G cols idx lines s = some L) : L.ok y cols := by
  cases s with
  | edge e => exact edgeLine_sound G cols idx y hy hcol e L h
  | mul v i =>
    simp only [stepLine, Option.bind_eq_bind] at h
    match hi : lines[i]? with
    | none => rw [hi] at h; cases h
    | some Li =>
      rw [hi] at h
      simp only [Option.bind_some] at h
      exact mulLine_sound cols idx v Li y hy (hl i Li hi) L h
  | comb b ts =>
    simp only [stepLine, combLine, Option.bind_eq_bind] at h
    match hb : lines[b]? with
    | none => rw [hb] at h; cases h
    | some B =>
      rw [hb] at h
      simp only [Option.bind_some] at h
      exact combAux_sound lines y cols hl ts (B.p, B.q) B.r L (hl b B hb).1 (hl b B hb).2 h

theorem run_sound (G : Graph) (cols : Array Mono) (idx : Std.HashMap Mono Nat) (y : Nat → Nat)
    (hy : ∀ v, y v < 3) (hcol : ∀ e ∈ G.edges.toList, y e.1 ≠ y e.2) :
    ∀ (cert : List Step) (lines out : Array Line), (∀ (i : Nat) (L : Line), lines[i]? = some L → L.ok y cols) →
      run G cols idx cert lines = some out → ∀ (i : Nat) (L : Line), out[i]? = some L → L.ok y cols := by
  intro cert
  induction cert with
  | nil =>
    intro lines out hl h
    simp only [run] at h
    cases h
    exact hl
  | cons s rest ih =>
    intro lines out hl h
    simp only [run, Option.bind_eq_bind] at h
    match hs : stepLine G cols idx lines s with
    | none => rw [hs] at h; cases h
    | some L =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      have hL := stepLine_sound G cols idx y hy hcol lines hl s L hs
      refine ih (lines.push L) out ?_ h
      intro i M hM
      rw [Array.getElem?_push] at hM
      split at hM
      · cases hM; exact hL
      · exact hl i M hM

/-- **Soundness, for every graph.** If the checker accepts a certificate, the graph has no
3-coloring. -/
theorem check_sound (G : Graph) (d : Nat) (cert : List Step) (h : check G d cert = true) : ¬ Colorable G := by
  rintro ⟨y, hy, hcol⟩
  unfold check at h
  simp only at h
  split at h
  · rename_i lines hrun
    split at h
    · rename_i L hL
      have hok := run_sound G (columns G.n d) (indexOf (columns G.n d)) y hy hcol cert #[] lines
        (fun i L h => by simp at h) hrun (lines.size - 1) L hL
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨hp, hq⟩, hr⟩ := h
      have hs := hok.1
      unfold formSem at hs
      rw [hp, hq, semW_zero] at hs
      exact hr (by omega)
    · cases h
  · cases h

/-! ## The certifying closed loop

The same closure as `Integrator.pcRefutes`: start from the edge equations; every line
whose leading column has degree below d is multiplied by every unknown and fed back; stop
when nothing new appears. Each new line is reduced by the pivots (the lines with a given
leading column), recorded as one `comb` step. A line whose form reduces to nothing while
its right side is not 0 is the contradiction 0 = r. Columns are ordered by degree, so a
line's leading column is its highest-degree term, and the lines with a leading column of
degree below d span every derived line of degree below d.

The loop itself is not proven; it doesn't need to be. Its answer goes through the proven
checker (`answerNoColoring`), so "no coloring" is only ever returned with a valid
certificate. -/

partial def certify (G : Graph) (d : Nat) : Option (List Step) := Id.run do
  let cols := columns G.n d
  let idx := indexOf cols
  let degOf := cols.map Integrator.monoDeg
  let mut lines : Array Line := #[]
  let mut steps : Array Step := #[]
  let mut pivot : Std.HashMap Nat Nat := {}
  let mut queue : Array Nat := #[]
  let mut pending : Array Step := ((List.range G.edges.size).map Step.edge).toArray
  let mut pi := 0
  let mut qi := 0
  while true do
    if pi < pending.size then
      let s := pending[pi]!
      pi := pi + 1
      match stepLine G cols idx lines s with
      | none => return none
      | some L =>
        steps := steps.push s
        lines := lines.push L
        let i := lines.size - 1
        -- reduce by the pivots, leading column first
        let mut cur : Line := L
        let mut terms : Array (Nat × Nat) := #[]
        let mut reducing := true
        while reducing do
          let s := cur.p ||| cur.q
          if s == 0 then reducing := false
          else
            let lead := Nat.log2 s
            match pivot.get? lead with
            | none => reducing := false
            | some j =>
              let P := lines[j]!
              let cl := Cert.coef3 cur.p cur.q lead % 3
              let cp := Cert.coef3 P.p P.q lead % 3
              let c := (3 - (cl * cp) % 3) % 3
              terms := terms.push (c, j)
              let f := addF (cur.p, cur.q) (scaleF c (P.p, P.q))
              cur := ⟨f.1, f.2, (cur.r + c * P.r) % 3⟩
        let mut fin := i
        if !terms.isEmpty then
          let cs := Step.comb i terms.toList
          match stepLine G cols idx lines cs with
          | none => return none
          | some M =>
            steps := steps.push cs
            lines := lines.push M
            fin := lines.size - 1
        let M := lines[fin]!
        if M.p == 0 && M.q == 0 then
          if M.r % 3 != 0 then return some steps.toList
        else
          let lead := Nat.log2 (M.p ||| M.q)
          pivot := pivot.insert lead fin
          if degOf[lead]! < d then queue := queue.push fin
    else if qi < queue.size then
      let i := queue[qi]!
      qi := qi + 1
      for v in [0:G.n] do
        pending := pending.push (Step.mul v i)
    else
      return none
  return none

/-- "No coloring", only when the closed loop's certificate passes the checker. -/
def answerNoColoring (G : Graph) (d : Nat) : Bool :=
  match certify G d with
  | some cert => check G d cert
  | none => false

/-- **The certifying closed loop's "no coloring" is sound, for every graph.** -/
theorem answer_sound (G : Graph) (d : Nat) (h : answerNoColoring G d = true) : ¬ Colorable G := by
  unfold answerNoColoring at h
  split at h
  · exact check_sound G d _ h
  · cases h

end PCCert
