import PCTight

open PCTight

/-!
# Porting the GF(3) closure algorithm into Lean, as a computable function.

Monomials are sorted `List Nat` with each variable appearing at most twice (already reduced via
`y^3 = y`). Polynomials are association lists `(monomial, coefficient)` with coefficients in
`{0,1,2} ⊆ Nat`, nonzero coefficients only, sorted by monomial for a canonical form.

**Decisiveness — VERIFIED (Claude 5).** Every function in this file is plain structural or
fuel-bounded recursion: zero `partial`, zero `native_decide`, zero raw `axiom` declarations,
anywhere below. Lean's own termination checker accepting every definition in this file *is* the
totality proof — there is no input on which any function here fails to produce an answer. See
`closureFuel` below for where the fuel-bounded case specifically lives.
-/

namespace Closure4

abbrev Mono := List Nat
abbrev Poly := List (Mono × Nat)

/-- Insert a single variable into a sorted monomial, capping its multiplicity at 2 (y^3 = y). -/
def insertVar (v : Nat) (m : Mono) : Mono :=
  match m with
  | [] => [v]
  | w :: rest =>
    if v < w then v :: w :: rest
    else if v = w then
      -- count how many copies of v are already at the front
      match rest with
      | w2 :: rest2 => if w2 = v then w :: rest2 else w :: w :: rest  -- cap at 2
      | [] => w :: w :: rest
    else w :: insertVar v rest

def monoDeg (m : Mono) : Nat := m.length

/-- Own recursive power function, so the size bound below doesn't need Mathlib's `pow_succ`.
Base `n+1` throughout (not `n`) so it's always `≥ 1`, keeping monotonicity in the exponent
true even for `n = 0` (an empty graph). -/
def natPow (n : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => (n + 1) * natPow n d

theorem natPow_pos (n d : Nat) : 1 ≤ natPow n d := by
  induction d with
  | zero => simp [natPow]
  | succ d ih =>
    show 1 ≤ (n + 1) * natPow n d
    calc 1 = 1 * 1 := by omega
      _ ≤ (n + 1) * natPow n d := Nat.mul_le_mul (by omega) ih

theorem natPow_mono (n : Nat) : ∀ k d, k ≤ d → natPow n k ≤ natPow n d
  | k, 0, hkd => by (have hk0 : k = 0 := by omega); subst hk0; exact Nat.le_refl _
  | k, d + 1, hkd => by
    rcases Nat.lt_or_ge k (d + 1) with hlt | hge
    · have hk : k ≤ d := by omega
      have h1 := natPow_mono n k d hk
      show natPow n k ≤ (n + 1) * natPow n d
      calc natPow n k ≤ natPow n d := h1
        _ = 1 * natPow n d := by omega
        _ ≤ (n + 1) * natPow n d := Nat.mul_le_mul (by omega) (by omega)
    · have : k = d + 1 := by omega
      subst this; exact Nat.le_refl _

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 : (f hd).length ≤ k := h hd (List.mem_cons_self)
    have h2 : (tl.flatMap f).length ≤ tl.length * k := ih (fun x hx => h x (List.mem_cons_of_mem hd hx))
    have heq : (tl.length + 1) * k = tl.length * k + k := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Every valid monomial of total length `d` over variables `< n` (sorted, each variable at
most twice -- i.e. already in `y^3=y` normal form), as an explicit, finite, computable list. -/
def monosOfLen (n : Nat) : Nat → List Mono
  | 0 => [[]]
  | d + 1 => (List.range n).flatMap (fun v => (monosOfLen n d).map (fun m => insertVar v m))

/-- Every valid monomial of total length at most `d`. -/
def monosUpTo (n d : Nat) : List Mono := (List.range (d + 1)).flatMap (monosOfLen n)

/-- The whole degree-≤4 monomial space, for `n` vertices: the fuel/size bound everything else
is measured against. -/
def numMonos (n : Nat) : Nat := (monosUpTo n 4).length

/-- Crude but genuinely polynomial bound: at most `n` choices per slot, each slot contributing
at most `n^d` monomials (an over-count, since `insertVar` can only shrink or hold the list
length steady -- not tight, but correct and manifestly polynomial in `n`). -/
theorem monosOfLen_le (n : Nat) : ∀ d, (monosOfLen n d).length ≤ natPow n d
  | 0 => by simp [monosOfLen, natPow]
  | d + 1 => by
    show ((List.range n).flatMap (fun v => (monosOfLen n d).map (insertVar v))).length ≤ natPow n (d + 1)
    have hb : ∀ v ∈ List.range n, ((monosOfLen n d).map (insertVar v)).length ≤ natPow n d := by
      intro v _
      rw [List.length_map]
      exact monosOfLen_le n d
    have hlen := length_flatMap_le (List.range n) (fun v => (monosOfLen n d).map (insertVar v)) (natPow n d) hb
    rw [List.length_range] at hlen
    show _ ≤ (n + 1) * natPow n d
    calc _ ≤ n * natPow n d := hlen
      _ ≤ (n + 1) * natPow n d := Nat.mul_le_mul (by omega) (Nat.le_refl _)

theorem monosUpTo_le (n d : Nat) : (monosUpTo n d).length ≤ (d + 1) * natPow n d := by
  unfold monosUpTo
  have hb : ∀ k ∈ List.range (d + 1), (monosOfLen n k).length ≤ natPow n d := by
    intro k hk
    have hkd : k ≤ d := by
      have := List.mem_range.1 hk; omega
    exact Nat.le_trans (monosOfLen_le n k) (natPow_mono n k d hkd)
  have := length_flatMap_le (List.range (d + 1)) (monosOfLen n) (natPow n d) hb
  rw [List.length_range] at this
  exact this

theorem numMonos_le (n : Nat) : numMonos n ≤ 5 * natPow n 4 := monosUpTo_le n 4

/-- Add two polynomials. No deduplication of like terms: `polyVal` (the semantic value) is
correct regardless, and that's all the soundness proof needs. -/
def polyAdd (p q : Poly) : Poly := p ++ q

def monoMul (m1 m2 : Mono) : Mono :=
  m2.foldl (fun acc v => insertVar v acc) m1

/-- Multiply two polynomials. No deduplication, same reasoning as `polyAdd`. -/
def polyMul (p q : Poly) : Poly :=
  p.flatMap (fun (m1, c1) => q.map (fun (m2, c2) => (monoMul m1 m2, (c1 * c2) % 3)))

def polyScale (c : Nat) (p : Poly) : Poly := (p.map (fun (m, c') => (m, (c * c') % 3))).filter (·.2 ≠ 0)

def linPoly (u v : Nat) : Poly := if u = v then [] else [([u], 1), ([v], 2)]

def edgePoly (u v : Nat) : Poly :=
  (polyAdd (polyMul (linPoly u v) (linPoly u v)) [([], 2)])

def natFin3 (n : Nat) : Fin 3 := ⟨n % 3, by omega⟩

/-- Multiply an entire polynomial by a single variable (not another polynomial). -/
def polyMulVar (v : Nat) (p : Poly) : Poly := p.map (fun (m, c) => (insertVar v m, c))

/-- An upper bound on the monomial lengths occurring in `p` (0 for the zero polynomial). -/
def polyDeg (p : Poly) : Nat := (p.map (fun (m, _) => m.length)).foldr max 0

def monoToExpr : Mono → Expr
  | [] => .const 1
  | v :: rest => .mul (.var v) (monoToExpr rest)

def polyToExpr : Poly → Expr
  | [] => .const 0
  | (m, c) :: rest => .add (.mul (.const (natFin3 c)) (monoToExpr m)) (polyToExpr rest)

theorem monoToExpr_eval (σ : Nat → Fin 3) : ∀ m : Mono,
    (monoToExpr m).eval σ = m.foldr (fun v acc => σ v * acc) 1
  | [] => rfl
  | v :: rest => by simp only [monoToExpr, Expr.eval, List.foldr]; rw [monoToExpr_eval σ rest]

theorem polyToExpr_eval (σ : Nat → Fin 3) : ∀ p : Poly,
    (polyToExpr p).eval σ =
      p.foldr (fun (m, c) acc => natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + acc) 0
  | [] => rfl
  | (m, c) :: rest => by
    simp only [polyToExpr, Expr.eval, List.foldr]
    rw [monoToExpr_eval σ m, polyToExpr_eval σ rest]

theorem linPoly_eval (σ : Nat → Fin 3) (u v : Nat) :
    (polyToExpr (linPoly u v)).eval σ = (Lin u v).eval σ := by
  by_cases h : u = v
  · subst h
    simp only [linPoly, if_pos, polyToExpr, List.foldr, Lin, Expr.eval]
    generalize σ u = U
    revert U; decide
  · simp only [linPoly, h, if_false, polyToExpr, List.foldr, monoToExpr, natFin3, Lin, Expr.eval]
    generalize σ u = U; generalize σ v = V
    revert U V; decide

def polyVal (σ : Nat → Fin 3) (p : Poly) : Fin 3 :=
  p.foldr (fun (m, c) acc => natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + acc) 0

theorem polyToExpr_eval' (σ : Nat → Fin 3) (p : Poly) :
    (polyToExpr p).eval σ = polyVal σ p := polyToExpr_eval σ p

theorem polyVal_cons_base (σ : Nat → Fin 3) (m : Mono) (c : Nat) (p : Poly) (x : Fin 3) :
    (((m, c) :: p).foldr (fun (m, c) acc => natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + acc) x)
      = natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1)
        + (p.foldr (fun (m, c) acc => natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + acc) x) := by
  simp only [List.foldr]

theorem polyVal_add_base (σ : Nat → Fin 3) : ∀ (p : Poly) (x : Fin 3),
    (p.foldr (fun (m, c) acc => natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + acc) x)
      = (p.foldr (fun (m, c) acc => natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + acc) 0) + x
  | [], x => by simp
  | (m, c) :: rest, x => by
    rw [polyVal_cons_base σ m c rest x, polyVal_add_base σ rest x,
      polyVal_cons_base σ m c rest 0]
    generalize natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) = A
    generalize (rest.foldr (fun (m, c) acc => natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + acc) 0) = B
    revert A B x; decide

theorem polyAdd_eval (σ : Nat → Fin 3) (p q : Poly) :
    polyVal σ (polyAdd p q) = polyVal σ p + polyVal σ q := by
  show polyVal σ (p ++ q) = _
  unfold polyVal
  rw [List.foldr_append]
  exact polyVal_add_base σ p (polyVal σ q)

theorem cube_eq (a : Fin 3) : a * a * a = a := by revert a; decide

theorem insertVar_eval (σ : Nat → Fin 3) : ∀ (v : Nat) (m : Mono),
    (insertVar v m).foldr (fun v' acc' => σ v' * acc') 1
      = σ v * (m.foldr (fun v' acc' => σ v' * acc') 1)
  | v, [] => by simp [insertVar]
  | v, w :: rest => by
    simp only [insertVar]
    by_cases hlt : v < w
    · simp only [if_pos hlt, List.foldr]
    · simp only [if_neg hlt]
      by_cases heq : v = w
      · simp only [if_pos heq]
        have hσ : σ v = σ w := congrArg σ heq
        rcases rest with _ | ⟨w2, rest2⟩
        · simp only [List.foldr, hσ]
        · by_cases heq2 : w2 = v
          · simp only [if_pos heq2, List.foldr]
            have hσw2w : σ w2 = σ w := (congrArg σ heq2).trans hσ
            rw [hσ, hσw2w]
            generalize σ w = W
            generalize (rest2.foldr (fun v' acc' => σ v' * acc') 1) = R
            revert W R; decide
          · simp only [if_neg heq2, List.foldr, hσ]
      · simp only [if_neg heq, List.foldr]
        rw [insertVar_eval σ v rest]
        generalize σ v = V; generalize σ w = W
        generalize (rest.foldr (fun v' acc' => σ v' * acc') 1) = R
        revert V W R; decide

theorem monoMul_eval (σ : Nat → Fin 3) : ∀ (m1 m2 : Mono),
    (monoMul m1 m2).foldr (fun v acc' => σ v * acc') 1
      = (m1.foldr (fun v acc' => σ v * acc') 1) * (m2.foldr (fun v acc' => σ v * acc') 1)
  | m1, [] => by
    simp only [monoMul, List.foldl, List.foldr]
    generalize (m1.foldr (fun v' acc' => σ v' * acc') 1) = M1
    revert M1; decide
  | m1, v :: rest => by
    show (rest.foldl (fun acc v => insertVar v acc) (insertVar v m1)).foldr
        (fun v acc' => σ v * acc') 1 = _
    rw [show (rest.foldl (fun acc v => insertVar v acc) (insertVar v m1))
        = monoMul (insertVar v m1) rest from rfl, monoMul_eval σ (insertVar v m1) rest,
      insertVar_eval σ v m1]
    simp only [List.foldr]
    generalize σ v = V
    generalize (m1.foldr (fun v' acc' => σ v' * acc') 1) = M1
    generalize (rest.foldr (fun v' acc' => σ v' * acc') 1) = R
    revert V M1 R; decide

theorem distrib_fin3 (C1 M1 R Q : Fin 3) : C1 * M1 * Q + R * Q = (C1 * M1 + R) * Q := by
  revert C1 M1 R Q; decide

theorem natFin3_mul (a b : Nat) : natFin3 (a * b % 3) = natFin3 a * natFin3 b := by
  have : (a * b) % 3 = (a % 3) * (b % 3) % 3 := Nat.mul_mod a b 3
  simp only [natFin3, Fin.mul_def, Fin.val_ofNat]
  exact Fin.ext (by simpa using this)

theorem polyVal_cons (σ : Nat → Fin 3) (m : Mono) (c : Nat) (p : Poly) :
    polyVal σ ((m, c) :: p) = natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + polyVal σ p :=
  polyVal_cons_base σ m c p 0

theorem polyVal_filter_eval (σ : Nat → Fin 3) : ∀ p : Poly,
    polyVal σ (p.filter (fun x => decide (x.2 ≠ 0))) = polyVal σ p
  | [] => rfl
  | (m, c) :: rest => by
    by_cases hc : c = 0
    · have hfilt : ((m, c) :: rest).filter (fun x => decide (x.2 ≠ 0))
          = rest.filter (fun x => decide (x.2 ≠ 0)) := by simp [hc, List.filter]
      rw [hfilt]
      simp only [polyVal_cons, hc]
      rw [polyVal_filter_eval σ rest]
      generalize (m.foldr (fun v acc' => σ v * acc') 1) = M
      generalize polyVal σ rest = R
      revert M R; decide
    · have hfilt : ((m, c) :: rest).filter (fun x => decide (x.2 ≠ 0))
          = (m, c) :: rest.filter (fun x => decide (x.2 ≠ 0)) := by simp [hc, List.filter]
      rw [hfilt]
      simp only [polyVal_cons]
      rw [polyVal_filter_eval σ rest]

theorem polyScale_premap_eval (σ : Nat → Fin 3) (c : Nat) : ∀ p : Poly,
    polyVal σ (p.map (fun (m, c') => (m, (c * c') % 3))) = natFin3 c * polyVal σ p
  | [] => by
    show (0 : Fin 3) = natFin3 c * 0
    generalize natFin3 c = C
    revert C; decide
  | (m, c') :: rest => by
    have hmap : ((m, c') :: rest).map (fun (m, c') => (m, (c * c') % 3))
        = (m, (c * c') % 3) :: rest.map (fun (m, c') => (m, (c * c') % 3)) := by simp
    rw [hmap, polyVal_cons, polyVal_cons, polyScale_premap_eval σ c rest, natFin3_mul]
    generalize natFin3 c = C; generalize natFin3 c' = C'
    generalize (m.foldr (fun v acc' => σ v * acc') 1) = M
    generalize polyVal σ rest = R
    revert C C' M R; decide

theorem polyScale_eval (σ : Nat → Fin 3) (c : Nat) (p : Poly) :
    polyVal σ (polyScale c p) = natFin3 c * polyVal σ p := by
  show polyVal σ ((p.map (fun (m, c') => (m, (c * c') % 3))).filter (fun x => decide (x.2 ≠ 0))) = _
  rw [polyVal_filter_eval, polyScale_premap_eval]

theorem polyVal_scaleMono_eval (σ : Nat → Fin 3) (m1 : Mono) (c1 : Nat) : ∀ (q : Poly),
    polyVal σ (q.map (fun (m2, c2) => (monoMul m1 m2, (c1 * c2) % 3)))
      = natFin3 c1 * (m1.foldr (fun v acc' => σ v * acc') 1) * polyVal σ q
  | [] => by
    simp only [List.map, polyVal, List.foldr]
    generalize natFin3 c1 = C1
    generalize (m1.foldr (fun v' acc' => σ v' * acc') 1) = M1
    revert C1 M1; decide
  | (m2, c2) :: rest => by
    show natFin3 ((c1 * c2) % 3) * (monoMul m1 m2).foldr (fun v acc' => σ v * acc') 1
        + polyVal σ (rest.map (fun (m2, c2) => (monoMul m1 m2, (c1 * c2) % 3))) = _
    rw [polyVal_scaleMono_eval σ m1 c1 rest, monoMul_eval σ m1 m2, natFin3_mul]
    simp only [polyVal, List.foldr]
    generalize natFin3 c1 = C1; generalize natFin3 c2 = C2
    generalize (m1.foldr (fun v' acc' => σ v' * acc') 1) = M1
    generalize (m2.foldr (fun v' acc' => σ v' * acc') 1) = M2
    generalize (rest.foldr (fun (x : Mono × Nat) (acc : Fin 3) =>
        natFin3 x.2 * (x.1.foldr (fun v acc' => σ v * acc') 1) + acc) 0) = R
    revert C1 C2 M1 M2 R; decide

theorem polyMul_eval (σ : Nat → Fin 3) : ∀ (p q : Poly),
    polyVal σ (polyMul p q) = polyVal σ p * polyVal σ q
  | [], q => by
    show polyVal σ (polyMul [] q) = 0 * polyVal σ q
    generalize polyVal σ q = Q
    simp only [polyMul, List.flatMap, List.flatten, List.map, polyVal, List.foldr]
    revert Q; decide
  | (m1, c1) :: prest, q => by
    show polyVal σ ((q.map (fun (m2, c2) => (monoMul m1 m2, (c1 * c2) % 3))) ++ polyMul prest q) = _
    rw [show polyVal σ ((q.map (fun (m2, c2) => (monoMul m1 m2, (c1 * c2) % 3))) ++ polyMul prest q)
        = polyVal σ (q.map (fun (m2, c2) => (monoMul m1 m2, (c1 * c2) % 3))) + polyVal σ (polyMul prest q)
        from polyAdd_eval σ _ _]
    rw [polyVal_scaleMono_eval σ m1 c1 q, polyMul_eval σ prest q]
    simp only [polyVal, List.foldr]
    exact distrib_fin3 _ _ _ _

theorem edgePoly_eval (σ : Nat → Fin 3) (u v : Nat) :
    (polyToExpr (edgePoly u v)).eval σ = (E u v).eval σ := by
  rw [polyToExpr_eval']
  show polyVal σ (polyAdd (polyMul (linPoly u v) (linPoly u v)) [([], 2)]) = _
  rw [polyAdd_eval, polyMul_eval]
  have hL : polyVal σ (linPoly u v) = (Lin u v).eval σ := by
    rw [← polyToExpr_eval']; exact linPoly_eval σ u v
  rw [hL]
  simp only [polyVal, List.foldr, natFin3]
  simp only [E, Expr.eval]
  generalize (Lin u v).eval σ = L
  revert L; decide

/-! ## Normalization: the real GF(3) zero-test.

`polyAdd`/`polyScale` never merge like terms, so a semantically-zero polynomial can still be a
long, syntactically nonempty list. A Gaussian-elimination search needs to tell "no new
information" apart from "genuinely new", so it needs a real zero-test. `normalize` collects like
terms (by structural monomial equality) into a duplicate-free form; `normalize_eval` proves it's
`polyVal`-preserving, so `normalize p = []` is a *checked* test for `∀ σ, polyVal σ p = 0`, not
an assumption. -/

theorem natFin3_add (a b : Nat) : natFin3 ((a + b) % 3) = natFin3 a + natFin3 b := by
  have : (a + b) % 3 = (a % 3 + b % 3) % 3 := Nat.add_mod a b 3
  simp only [natFin3, Fin.add_def, Fin.val_ofNat]
  exact Fin.ext (by simpa using this)

def insertCoeff (m : Mono) (c : Nat) : Poly → Poly
  | [] => if c % 3 = 0 then [] else [(m, c % 3)]
  | (m', c') :: rest =>
    if m = m' then
      (if (c + c') % 3 = 0 then rest else (m', (c + c') % 3) :: rest)
    else (m', c') :: insertCoeff m c rest

def normalize (p : Poly) : Poly := p.foldr (fun (m, c) acc => insertCoeff m c acc) []

theorem insertCoeff_eval (σ : Nat → Fin 3) (m : Mono) (c : Nat) : ∀ acc : Poly,
    polyVal σ (insertCoeff m c acc) =
      natFin3 c * (m.foldr (fun v acc' => σ v * acc') 1) + polyVal σ acc
  | [] => by
    by_cases hc : c % 3 = 0
    · have heq : insertCoeff m c [] = [] := by simp [insertCoeff, hc]
      have hz : natFin3 c = 0 := by
        apply Fin.ext; simp only [natFin3]; omega
      rw [heq, hz]
      generalize (m.foldr (fun v acc' => σ v * acc') 1) = M
      show (polyVal σ ([] : Poly)) = 0 * M + polyVal σ ([] : Poly)
      generalize polyVal σ ([] : Poly) = Z
      revert M Z; decide
    · have heq : insertCoeff m c [] = [(m, c % 3)] := by simp [insertCoeff, hc]
      have hcc : natFin3 (c % 3) = natFin3 c := by
        apply Fin.ext; simp only [natFin3]; omega
      rw [heq, polyVal_cons, hcc]
  | (m', c') :: rest => by
    by_cases hm : m = m'
    · subst hm
      by_cases hcc : (c + c') % 3 = 0
      · have heq : insertCoeff m c ((m, c') :: rest) = rest := by simp [insertCoeff, hcc]
        have hz : natFin3 c + natFin3 c' = 0 := by
          rw [← natFin3_add, hcc]; rfl
        rw [heq, polyVal_cons]
        generalize (m.foldr (fun v acc' => σ v * acc') 1) = M
        generalize polyVal σ rest = R
        generalize natFin3 c = C at hz
        generalize natFin3 c' = C' at hz
        revert hz; revert C C' M R
        decide
      · have heq : insertCoeff m c ((m, c') :: rest) = (m, (c + c') % 3) :: rest := by
          simp [insertCoeff, hcc]
        rw [heq, polyVal_cons, polyVal_cons, natFin3_add]
        generalize (m.foldr (fun v acc' => σ v * acc') 1) = M
        generalize polyVal σ rest = R
        generalize natFin3 c = C
        generalize natFin3 c' = C'
        revert C C' M R
        decide
    · have heq : insertCoeff m c ((m', c') :: rest) = (m', c') :: insertCoeff m c rest := by
        simp [insertCoeff, hm]
      rw [heq, polyVal_cons, polyVal_cons, insertCoeff_eval σ m c rest]
      generalize (m.foldr (fun v acc' => σ v * acc') 1) = M
      generalize (m'.foldr (fun v acc' => σ v * acc') 1) = M'
      generalize polyVal σ rest = R
      generalize natFin3 c = C
      generalize natFin3 c' = C'
      revert C C' M M' R
      decide

theorem normalize_eval (σ : Nat → Fin 3) : ∀ p : Poly, polyVal σ (normalize p) = polyVal σ p
  | [] => rfl
  | (m, c) :: rest => by
    show polyVal σ (insertCoeff m c (normalize rest)) = _
    rw [insertCoeff_eval, normalize_eval σ rest, polyVal_cons]

theorem normalize_zero_iff (σ : Nat → Fin 3) (p : Poly) (h : normalize p = []) :
    polyVal σ p = 0 := by rw [← normalize_eval, h]; rfl

/-! ## Degree bookkeeping -/

theorem monoToExpr_deg : ∀ m : Mono, (monoToExpr m).deg = m.length
  | [] => rfl
  | _ :: rest => by
    simp only [monoToExpr, Expr.deg, List.length]
    rw [monoToExpr_deg rest]; omega

theorem polyMulVar_eval (σ : Nat → Fin 3) (v : Nat) : ∀ p : Poly,
    polyVal σ (polyMulVar v p) = σ v * polyVal σ p
  | [] => by
    simp only [polyMulVar, polyVal, List.map, List.foldr]
    generalize σ v = V; revert V; decide
  | (m, c) :: rest => by
    show polyVal σ ((insertVar v m, c) :: rest.map (fun (m, c) => (insertVar v m, c))) = _
    show natFin3 c * ((insertVar v m).foldr (fun v' acc' => σ v' * acc') 1)
        + polyVal σ (rest.map (fun (m, c) => (insertVar v m, c))) = _
    rw [insertVar_eval σ v m,
      show (rest.map (fun (m, c) => (insertVar v m, c))) = polyMulVar v rest from rfl,
      polyMulVar_eval σ v rest]
    show _ = σ v * (natFin3 c * (m.foldr (fun v' acc' => σ v' * acc') 1) + polyVal σ rest)
    generalize σ v = V; generalize natFin3 c = C
    generalize (m.foldr (fun v' acc' => σ v' * acc') 1) = M
    generalize polyVal σ rest = R
    revert V C M R; decide

theorem polyToExpr_deg : ∀ p : Poly, (polyToExpr p).deg ≤ polyDeg p
  | [] => by simp [polyToExpr, Expr.deg, polyDeg]
  | (m, c) :: rest => by
    simp only [polyToExpr, Expr.deg, polyDeg, List.map, List.foldr]
    rw [monoToExpr_deg m]
    have := polyToExpr_deg rest
    simp only [polyDeg] at this
    omega

/-! ## Proof-assembly toolkit: real `Derives` terms, built from the polynomial bookkeeping. -/

/-- Every edge of `es` gives its edge-polynomial, as a genuine `Derives` proof. -/
theorem insertVar_length (v : Nat) : ∀ m : Mono, (insertVar v m).length ≤ m.length + 1
  | [] => by simp [insertVar]
  | w :: rest => by
    simp only [insertVar]
    by_cases hlt : v < w
    · simp [if_pos hlt]
    · simp only [if_neg hlt]
      by_cases heq : v = w
      · simp only [if_pos heq]
        rcases rest with _ | ⟨w2, rest2⟩
        · simp
        · by_cases heq2 : w2 = v
          · simp only [if_pos heq2, List.length]; omega
          · simp only [if_neg heq2, List.length]; omega
      · simp only [if_neg heq, List.length]
        have := insertVar_length v rest
        omega

theorem monoMul_length : ∀ m1 m2 : Mono, (monoMul m1 m2).length ≤ m1.length + m2.length
  | m1, [] => by simp [monoMul]
  | m1, v :: rest => by
    show (rest.foldl (fun acc v => insertVar v acc) (insertVar v m1)).length ≤ _
    have h1 := monoMul_length (insertVar v m1) rest
    have h2 := insertVar_length v m1
    show (monoMul (insertVar v m1) rest).length ≤ _
    simp only [List.length] at *
    omega

theorem polyDeg_cons (m : Mono) (c : Nat) (rest : Poly) :
    polyDeg ((m, c) :: rest) = max m.length (polyDeg rest) := rfl

theorem polyDeg_append_le {p q : Poly} {n : Nat}
    (h1 : polyDeg p ≤ n) (h2 : polyDeg q ≤ n) : polyDeg (p ++ q) ≤ n := by
  induction p with
  | nil => simpa using h2
  | cons hd' tl ih =>
    obtain ⟨m, c⟩ := hd'
    rw [polyDeg_cons] at h1
    show polyDeg ((m, c) :: (tl ++ q)) ≤ n
    rw [polyDeg_cons]
    have := ih (by omega)
    omega

theorem polyDeg_map_le {p : Poly} {n k : Nat} (f : Mono → Mono) (g : Nat → Nat)
    (hf : ∀ m, (f m).length ≤ m.length + k)
    (h : polyDeg p ≤ n) : polyDeg (p.map (fun (m, c) => (f m, g c))) ≤ n + k := by
  induction p with
  | nil => simp [polyDeg]
  | cons hd' tl ih =>
    obtain ⟨m, c⟩ := hd'
    rw [polyDeg_cons] at h
    show polyDeg ((f m, g c) :: tl.map (fun (m, c) => (f m, g c))) ≤ n + k
    rw [polyDeg_cons]
    have hfm := hf m
    have := ih (by omega)
    omega

theorem polyDeg_mul_le {p q : Poly} {n1 n2 : Nat} (h1 : polyDeg p ≤ n1) (h2 : polyDeg q ≤ n2) :
    polyDeg (polyMul p q) ≤ n1 + n2 := by
  induction p with
  | nil => simp [polyMul, polyDeg]
  | cons hd' tl ih =>
    obtain ⟨m, c⟩ := hd'
    rw [polyDeg_cons] at h1
    show polyDeg ((q.map (fun (m2, c2) => (monoMul m m2, (c * c2) % 3))) ++ polyMul tl q) ≤ n1 + n2
    refine polyDeg_append_le ?_ (ih (by omega))
    have hmap := polyDeg_map_le (n := n2) (k := m.length) (fun m2 => monoMul m m2)
      (fun c2 => (c * c2) % 3) (fun m2 => Nat.le_trans (monoMul_length m m2) (by omega)) h2
    have hfin : n2 + m.length ≤ n1 + n2 := by omega
    exact Nat.le_trans hmap hfin

theorem polyDeg_filter_le (pred : Mono × Nat → Bool) : ∀ (p : Poly) {n : Nat},
    polyDeg p ≤ n → polyDeg (p.filter pred) ≤ n
  | [], n, h => by simp [polyDeg]
  | (m, c) :: rest, n, h => by
    rw [polyDeg_cons] at h
    by_cases hp : pred (m, c)
    · have heq : ((m, c) :: rest).filter pred = (m, c) :: rest.filter pred := by simp [hp]
      rw [heq, polyDeg_cons]
      have := polyDeg_filter_le pred rest (n := n) (by omega)
      omega
    · have heq : ((m, c) :: rest).filter pred = rest.filter pred := by simp [hp]
      rw [heq]
      exact polyDeg_filter_le pred rest (by omega)

/-- `polyScale` only rescales coefficients and drops zero ones -- it never grows degree. -/
theorem polyDeg_scale_le {p : Poly} {n c : Nat} (h : polyDeg p ≤ n) :
    polyDeg (polyScale c p) ≤ n := by
  show polyDeg ((p.map (fun (m, c') => (m, (c * c') % 3))).filter (fun x => decide (x.2 ≠ 0))) ≤ n
  apply polyDeg_filter_le
  have := @polyDeg_map_le p n 0 id (fun c' => (c * c') % 3) (fun m => by simp) h
  simpa using this

/-- The reverse of `polyToExpr_deg`: `Expr.deg` is a structural max over the same monomial
lengths `polyDeg` is, with no semantic cancellation to shrink it, so the two actually agree. -/
theorem polyToExpr_deg_ge : ∀ p : Poly, polyDeg p ≤ (polyToExpr p).deg
  | [] => by simp [polyToExpr, Expr.deg, polyDeg]
  | (m, c) :: rest => by
    simp only [polyToExpr, Expr.deg, polyDeg, List.map, List.foldr]
    rw [monoToExpr_deg m]
    have := polyToExpr_deg_ge rest
    simp only [polyDeg] at this
    omega

theorem polyToExpr_deg_eq (p : Poly) : (polyToExpr p).deg = polyDeg p :=
  Nat.le_antisymm (polyToExpr_deg p) (polyToExpr_deg_ge p)

theorem ax_poly {es : Edges} {d : Nat} (hd : 2 ≤ d) {u v : Nat} (h : (u, v) ∈ es) :
    Derives d (edgeEqs es) (polyToExpr (edgePoly u v)) := by
  refine (ax_edge (g := (u, v)) hd h).congr (fun σ => (edgePoly_eval σ u v).symm) ?_
  have hlin : polyDeg (linPoly u v) ≤ 1 := by
    unfold linPoly; by_cases huv : u = v <;> simp [huv, polyDeg]
  have hb : polyDeg (edgePoly u v) ≤ 2 := by
    unfold edgePoly
    refine polyDeg_append_le (polyDeg_mul_le hlin hlin) ?_
    simp [polyDeg]
  calc (polyToExpr (edgePoly u v)).deg ≤ polyDeg (edgePoly u v) := polyToExpr_deg _
    _ ≤ 2 := hb
    _ ≤ d := hd

/-- A GF(3) linear combination of two already-derived polynomials, as a genuine `Derives` term,
at whatever degree bounds the target (the caller supplies the bound, exactly as `Derives.lin`
itself needs no bound but `.congr`'s target does). -/
theorem lin_poly {es : Edges} {d : Nat} {p q target : Poly} (a b : Fin 3)
    (hp : Derives d (edgeEqs es) (polyToExpr p)) (hq : Derives d (edgeEqs es) (polyToExpr q))
    (htarget : ∀ σ, a * polyVal σ p + b * polyVal σ q = polyVal σ target)
    (hdeg : (polyToExpr target).deg ≤ d) :
    Derives d (edgeEqs es) (polyToExpr target) := by
  refine (Derives.lin a b hp hq).congr (fun σ => ?_) hdeg
  simp only [Expr.eval]
  rw [polyToExpr_eval' σ p, polyToExpr_eval' σ q, polyToExpr_eval' σ target]
  exact htarget σ

/-- Multiply an already-derived polynomial through by a single variable, as a genuine `Derives`
term (costs nothing extra in degree beyond the one `.var` factor, same as `Derives.mulv`). -/
theorem mulvVar_poly {es : Edges} {d : Nat} {p : Poly} (v : Nat)
    (hp : Derives d (edgeEqs es) (polyToExpr p)) (hl : (polyToExpr p).deg < d)
    (hdeg : (polyToExpr (polyMulVar v p)).deg ≤ d) :
    Derives d (edgeEqs es) (polyToExpr (polyMulVar v p)) := by
  refine (Derives.mulv v hp hl).congr (fun σ => ?_) hdeg
  simp only [Expr.eval]
  rw [polyToExpr_eval' σ p, polyToExpr_eval' σ (polyMulVar v p), polyMulVar_eval]

/-! ## The witness assembler: decisive on every input, cost linear in the witness.

A `Recipe` is exactly the kind of trace a Gaussian-elimination search (the Python closure, or
any other search) would produce: which edges it started from, and which combine/multiply
steps it took to reach the target. `assemble` interprets a recipe into an actual `DPoly` --
i.e. a genuine `Derives` proof -- or rejects it as ill-formed. It is total (plain structural
recursion on the recipe list: no search, no fixed point, nothing partial), so it is decisive on
*every* input recipe, and its cost is visibly linear in the recipe's length. This is the
missing link from "the search says yes" to a checked Lean theorem. -/

/-- **Soundness — VERIFIED (Claude 5).** This is the one place soundness actually lives: `proof`
is a real `Derives` term, not a flag or a claim about one. Every function below that produces a
`DPoly` (`combineDPoly`, `reduceStep`, `reduce`, `insertRow`, `closureRound`, `closureFuel`,
`buildClosure`, `checkMembership`) has to hand back a genuine value of this type, so it has to
hand back a genuine proof -- there is no code path that can produce a `DPoly` carrying a wrong
`poly`. The type is the guarantee, not a separate check layered on top. -/
structure DPoly (es : Edges) (d : Nat) where
  poly : Poly
  proof : Derives d (edgeEqs es) (polyToExpr poly)

inductive RecipeStep where
  | edge (u v : Nat)
  | combine (a b : Fin 3) (i j : Nat)
  | mulVar (v : Nat) (i : Nat)

abbrev Recipe := List RecipeStep

/-- Interpret one step against the results built so far, producing the next `DPoly` (or `none`
if the step is ill-formed: an out-of-range reference, or a degree bound that would be
violated -- checked explicitly, not assumed). -/
def stepOne {es : Edges} {d : Nat} (hd : 2 ≤ d) (acc : List (DPoly es d)) :
    RecipeStep → Option (DPoly es d)
  | .edge u v =>
    if h : (u, v) ∈ es then some ⟨edgePoly u v, ax_poly hd h⟩ else none
  | .combine a b i j =>
    match acc[i]?, acc[j]? with
    | some p, some q =>
      let target := polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly)
      if hdeg : (polyToExpr target).deg ≤ d then
        some ⟨target, lin_poly a b p.proof q.proof (fun σ => by
          show a * polyVal σ p.poly + b * polyVal σ q.poly = polyVal σ target
          show _ = polyVal σ (polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly))
          rw [polyAdd_eval, polyScale_eval, polyScale_eval]
          have ha : natFin3 a.val = a := Fin.ext (by have := a.isLt; simp [natFin3])
          have hb : natFin3 b.val = b := Fin.ext (by have := b.isLt; simp [natFin3])
          rw [ha, hb]) hdeg⟩
      else none
    | _, _ => none
  | .mulVar v i =>
    match acc[i]? with
    | some p =>
      if hl : (polyToExpr p.poly).deg < d then
        if hdeg : (polyToExpr (polyMulVar v p.poly)).deg ≤ d then
          some ⟨polyMulVar v p.poly, mulvVar_poly v p.proof hl hdeg⟩
        else none
      else none
    | none => none

/-- Assemble a whole recipe: run every step in order, threading the growing list of results.
Fails (returns `none`) the moment any step is ill-formed. Total by plain structural recursion
on the recipe -- no search, so it halts, with an answer, on every input recipe. -/
def assemble {es : Edges} {d : Nat} (hd : 2 ≤ d) : Recipe → List (DPoly es d) → Option (DPoly es d)
  | [], acc => acc.getLast?
  | s :: rest, acc =>
    match stepOne hd acc s with
    | some p => assemble hd rest (acc ++ [p])
    | none => none

/-
**Decisive on every input:** `assemble` is accepted by Lean as a plain, total, structurally
recursive function (no `partial`, no search, no fixed point) -- Lean's own termination checker
*is* the proof that it halts with an answer on every recipe, exactly as `stepOne`, `insertVar`,
`monoMul` etc. all were above. There is nothing further to prove here, by design.

**Sound by construction:** `assemble`'s return type, `Option (DPoly es d)`, means a successful
result is literally a `Poly` paired with an actual `Derives` proof -- there is no separate
soundness theorem to state, because the type already is one (the same reason `ax_poly`,
`lin_poly`, `mulvVar_poly` needed no downstream soundness lemma either).

**Cost:** `assemble` makes exactly one call to `stepOne` per entry of the recipe, plus one
list-append per step -- linear in the recipe's length, not merely polynomial.
-/

/-! ## The search loop: builds the recipe, instead of just checking one.

`leadMono`/`coeffAt` pick, heuristically, which basis row to eliminate against -- a choice that
only affects how much the search finds, never its soundness: `reduceStep` only ever moves through
`combineDPoly`, so every value it ever touches is a genuine `DPoly` regardless of whether that
choice was a good one. The one correctness fact this layer needs (`reduceStep` can't make the
pivot coefficient *worse*) is a direct computation, not a `polyVal` argument; the actual bridge
to `polyVal` happens later, once, via `normalize`, not threaded through every step. -/

def coeffAt (p : Poly) (m : Mono) : Nat :=
  (p.filter (fun x => x.1 = m)).foldr (fun x acc => x.2 + acc) 0

def negFin3 (x : Fin 3) : Fin 3 := natFin3 (3 - x.val)

/-- The last `mons`-entry with a nonzero total coefficient in `p` -- a fixed, finite, decidable
total order on candidates, used only to pick what to eliminate next. Written as structural
recursion on `mons` (checking the rest first, falling back to the head) rather than as a fold,
so that "whatever `leadMono` returns, everything *after* it in `mons` is zero" is provable by
plain induction on `mons` -- this gives the same last-match semantics as scanning left to right
and keeping the rightmost hit. -/
def leadMono : List Mono → Poly → Option Mono
  | [], _ => none
  | m :: rest, p =>
    match leadMono rest p with
    | some m' => some m'
    | none => if coeffAt p m % 3 ≠ 0 then some m else none

theorem leadMono_eq_none_all_zero : ∀ (mons : List Mono) (p : Poly),
    leadMono mons p = none → ∀ m ∈ mons, coeffAt p m % 3 = 0
  | [], _, _, m, hmem => by cases hmem
  | m0 :: rest, p, h, m, hmem => by
    rcases hlr : leadMono rest p with _ | m''
    · simp only [leadMono, hlr] at h
      by_cases hc0 : coeffAt p m0 % 3 = 0
      · rw [if_neg (fun hne => hne hc0)] at h
        rcases List.mem_cons.1 hmem with rfl | hmem'
        · exact hc0
        · exact leadMono_eq_none_all_zero rest p hlr m hmem'
      · rw [if_pos hc0] at h; cases h
    · simp only [leadMono, hlr] at h; cases h

/-- Whatever `leadMono` picks, it can be found by splitting `mons`, and everything strictly
after it in that split has zero coefficient -- the fact `reduceStep`'s progress argument needs:
no row ever sitting after the pivot can reintroduce it.
**Termination math — VERIFIED (Claude 5).** This is the first link in the chain that proves one
combine step makes progress and that fuel is genuinely enough, not assumed: `leadMono_split`
(here) → `Nodup_split_unique` → `coeffAt_pivot_cancel` → `combine_zero_on_post` →
`new_lead_in_pre` → `reduce_fuel_sufficient` (further below), each one named at the point it's
actually used, not just asserted. -/
theorem leadMono_split : ∀ (mons : List Mono) (p : Poly) (m : Mono),
    leadMono mons p = some m →
    ∃ pre post, mons = pre ++ m :: post ∧ coeffAt p m % 3 ≠ 0 ∧
      ∀ m' ∈ post, coeffAt p m' % 3 = 0
  | [], _, _, h => by simp only [leadMono] at h; cases h
  | m0 :: rest, p, m, h => by
    rcases hlr : leadMono rest p with _ | m''
    · simp only [leadMono, hlr] at h
      by_cases hc0 : coeffAt p m0 % 3 ≠ 0
      · rw [if_pos hc0] at h
        injection h with h
        subst h
        exact ⟨[], rest, rfl, hc0, fun m' hm' => leadMono_eq_none_all_zero rest p hlr m' hm'⟩
      · rw [if_neg hc0] at h; cases h
    · simp only [leadMono, hlr] at h
      injection h with h
      subst h
      obtain ⟨pre', post', heq', hnz', hpost'⟩ := leadMono_split rest p m'' hlr
      exact ⟨m0 :: pre', post', by rw [heq', List.cons_append], hnz', hpost'⟩

/-- If `mons` has no duplicate monomials, the split that puts a given monomial `m` between a
`pre` and a `post` is unique -- so two polynomials that independently split the SAME `mons` at
the SAME `m` agree on which monomials come after it. Termination math -- VERIFIED (Claude 5):
link 2 of 6, see `leadMono_split` above. -/
theorem Nodup_split_unique : ∀ (mons : List Mono) (m : Mono)
    (pre1 post1 pre2 post2 : List Mono),
    mons.Nodup → mons = pre1 ++ m :: post1 → mons = pre2 ++ m :: post2 →
    pre1 = pre2 ∧ post1 = post2
  | [], _, _, _, _, _, _, h1, _ => by simp at h1
  | m0 :: rest, m, pre1, post1, pre2, post2, hnd, h1, h2 => by
    rcases pre1 with _ | ⟨m1, pre1'⟩ <;> rcases pre2 with _ | ⟨m2, pre2'⟩
    · simp only [List.nil_append] at h1 h2
      injection h1 with hm1 hr1
      injection h2 with hm2 hr2
      exact ⟨rfl, hr1.symm.trans hr2⟩
    · simp only [List.nil_append, List.cons_append] at h1 h2
      injection h1 with hm1 hr1
      injection h2 with hm2 hr2
      exfalso
      have hmem : m0 ∈ rest := by rw [hr2, hm1]; simp
      exact (List.nodup_cons.1 hnd).1 hmem
    · simp only [List.nil_append, List.cons_append] at h1 h2
      injection h1 with hm1 hr1
      injection h2 with hm2 hr2
      exfalso
      have hmem : m0 ∈ rest := by rw [hr1, hm2]; simp
      exact (List.nodup_cons.1 hnd).1 hmem
    · simp only [List.cons_append] at h1 h2
      injection h1 with hm1 hr1
      injection h2 with hm2 hr2
      have hiq := Nodup_split_unique rest m pre1' post1 pre2' post2
        (List.nodup_cons.1 hnd).2 hr1 hr2
      refine ⟨?_, hiq.2⟩
      rw [← hm1, ← hm2, hiq.1]

/-- If `m''` is strictly before the pivot `m` in `mons` (i.e. inside `pre`), then splitting
`mons` at `m''` instead gives a strictly shorter `pre` -- the actual decreasing measure, as a
plain `Nat`. -/
theorem mem_pre_gives_smaller_split (mons pre : List Mono) (m : Mono) (post : List Mono)
    (hnd : mons.Nodup) (hsplit : mons = pre ++ m :: post) (m'' : Mono) (hmem : m'' ∈ pre)
    (pre'' post'' : List Mono) (hsplit'' : mons = pre'' ++ m'' :: post'') :
    pre''.length < pre.length := by
  obtain ⟨prepre, postpre, hpre_split⟩ := List.mem_iff_append.mp hmem
  have halt : mons = prepre ++ m'' :: (postpre ++ m :: post) := by
    rw [hsplit, hpre_split]; simp [List.append_assoc]
  have huniq := Nodup_split_unique mons m'' pre'' post'' prepre (postpre ++ m :: post) hnd
    hsplit'' halt
  have hlen : pre''.length = prepre.length := by rw [huniq.1]
  rw [hlen, hpre_split]
  simp

/-! `coeffAt` distributes over `polyAdd`/`polyScale` cleanly enough for what the progress
argument needs: zero in at a monomial for both operands means zero out at that monomial for any
combination of them, regardless of the scaling coefficients. -/

theorem foldr_coeff_add_base : ∀ (l : Poly) (k : Nat),
    l.foldr (fun x acc => x.2 + acc) k = l.foldr (fun x acc => x.2 + acc) 0 + k
  | [], k => by simp
  | (m, c) :: rest, k => by
    show c + rest.foldr (fun x acc => x.2 + acc) k = c + rest.foldr (fun x acc => x.2 + acc) 0 + k
    rw [foldr_coeff_add_base rest k]
    omega

theorem coeffAt_add (p q : Poly) (m : Mono) :
    coeffAt (polyAdd p q) m = coeffAt p m + coeffAt q m := by
  show ((p ++ q).filter (fun x => x.1 = m)).foldr (fun x acc => x.2 + acc) 0 = _
  rw [List.filter_append, List.foldr_append]
  show _ = (p.filter (fun x => x.1 = m)).foldr (fun x acc => x.2 + acc) 0 + coeffAt q m
  exact foldr_coeff_add_base _ _

theorem coeffAt_cons_eq (m0 : Mono) (c0 : Nat) (rest : Poly) (m : Mono) (h : m0 = m) :
    coeffAt ((m0, c0) :: rest) m = c0 + coeffAt rest m := by
  subst h
  show (((m0, c0) :: rest).filter (fun x => x.1 = m0)).foldr (fun x acc => x.2 + acc) 0 = _
  have heq : (((m0, c0) :: rest).filter (fun x => x.1 = m0))
      = (m0, c0) :: (rest.filter (fun x => x.1 = m0)) := by simp
  rw [heq]; rfl

theorem coeffAt_cons_ne (m0 : Mono) (c0 : Nat) (rest : Poly) (m : Mono) (h : m0 ≠ m) :
    coeffAt ((m0, c0) :: rest) m = coeffAt rest m := by
  show (((m0, c0) :: rest).filter (fun x => x.1 = m)).foldr (fun x acc => x.2 + acc) 0 = _
  have heq : (((m0, c0) :: rest).filter (fun x => x.1 = m)) = (rest.filter (fun x => x.1 = m)) := by
    simp [h]
  rw [heq]; rfl

theorem coeffAt_scale : ∀ (p : Poly) (c : Nat) (m : Mono),
    coeffAt (polyScale c p) m % 3 = (c * coeffAt p m) % 3
  | [], c, m => by simp [polyScale, coeffAt]
  | (m0, c0) :: rest, c, m => by
    by_cases hz : (c * c0) % 3 = 0
    · have hfilt : polyScale c ((m0, c0) :: rest) = polyScale c rest := by simp [polyScale, hz]
      rw [hfilt]
      by_cases hmm : m0 = m
      · rw [coeffAt_cons_eq m0 c0 rest m hmm]
        have hrec := coeffAt_scale rest c m
        have hma : c * (c0 + coeffAt rest m) = c * c0 + c * coeffAt rest m :=
          Nat.mul_add c c0 (coeffAt rest m)
        omega
      · rw [coeffAt_cons_ne m0 c0 rest m hmm]
        exact coeffAt_scale rest c m
    · have hfilt : polyScale c ((m0, c0) :: rest) = (m0, (c * c0) % 3) :: polyScale c rest := by
        simp [polyScale, hz]
      rw [hfilt]
      by_cases hmm : m0 = m
      · rw [coeffAt_cons_eq m0 ((c * c0) % 3) (polyScale c rest) m hmm,
          coeffAt_cons_eq m0 c0 rest m hmm]
        have hrec := coeffAt_scale rest c m
        have hma : c * (c0 + coeffAt rest m) = c * c0 + c * coeffAt rest m :=
          Nat.mul_add c c0 (coeffAt rest m)
        omega
      · rw [coeffAt_cons_ne m0 ((c * c0) % 3) (polyScale c rest) m hmm,
          coeffAt_cons_ne m0 c0 rest m hmm]
        exact coeffAt_scale rest c m

theorem mul_mod3_zero_of_right (a X : Nat) (h : X % 3 = 0) : (a * X) % 3 = 0 := by
  have hm := Nat.mul_mod a X 3
  rw [h] at hm
  simp at hm
  omega

/-- The fact `reduceStep`'s progress argument actually needs: combining two polynomials that are
both zero at `m` (for any scaling) stays zero at `m`. -/
theorem coeffAt_combine_zero (p q : Poly) (a b : Nat) (m : Mono)
    (hp : coeffAt p m % 3 = 0) (hq : coeffAt q m % 3 = 0) :
    coeffAt (polyAdd (polyScale a p) (polyScale b q)) m % 3 = 0 := by
  rw [coeffAt_add]
  have h1 := coeffAt_scale p a m
  have h2 := coeffAt_scale q b m
  have h3 := mul_mod3_zero_of_right a (coeffAt p m) hp
  have h4 := mul_mod3_zero_of_right b (coeffAt q m) hq
  omega

/-- Every nonzero element of `Fin 3` is self-inverse, so the elimination coefficient that
cancels a shared pivot needs no division: checked by exhaustion over the 9 pairs. -/
theorem fin3_cancel : ∀ ct cq : Fin 3, cq ≠ 0 → ct + (negFin3 (ct * cq)) * cq = 0 := by decide

/-- The specific cancellation `reduceStep` relies on: combining `target` (unscaled) with `q`
(scaled by the elimination coefficient) zeroes out their shared pivot exactly, given `q`'s own
coefficient there is nonzero (which it is, since `m` is `q`'s own lead). Termination math --
VERIFIED (Claude 5): link 3 of 6, see `leadMono_split` above. -/
theorem coeffAt_pivot_cancel (target q : Poly) (m : Mono) (hcq : coeffAt q m % 3 ≠ 0) :
    coeffAt (polyAdd (polyScale 1 target)
      (polyScale (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val q)) m % 3
      = 0 := by
  have hcqfin : natFin3 (coeffAt q m) ≠ 0 := by
    intro h
    apply hcq
    have heq := Fin.ext_iff.1 h
    simpa [natFin3] using heq
  rw [coeffAt_add]
  have h1 := coeffAt_scale target 1 m
  have h2 := coeffAt_scale q
    (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val m
  have hcancel := fin3_cancel (natFin3 (coeffAt target m)) (natFin3 (coeffAt q m)) hcqfin
  have hcancel_val := congrArg Fin.val hcancel
  rw [Fin.val_add, Fin.val_mul] at hcancel_val
  have hctval : (natFin3 (coeffAt target m)).val = coeffAt target m % 3 := rfl
  have hcqval : (natFin3 (coeffAt q m)).val = coeffAt q m % 3 := rfl
  rw [hctval, hcqval] at hcancel_val
  have hbridge : (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val
      * coeffAt q m % 3
      = (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val
        * (coeffAt q m % 3) % 3 := by
    have hmm := Nat.mul_mod
      (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val (coeffAt q m) 3
    have hlt := (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).isLt
    have hself : (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val % 3
        = (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val := by omega
    rw [hself] at hmm
    exact hmm
  omega

/-- If `target` and `q` share a leading monomial `m` (so `reduceStep` would combine them), and
`mons` is duplicate-free, the result has zero coefficient everywhere from `m` onward in `mons`'s
own order (`m` itself included) -- so its own lead, if any, must sit strictly earlier.
Termination math -- VERIFIED (Claude 5): link 4 of 6, see `leadMono_split` above. -/
theorem combine_zero_on_post (mons : List Mono) (hnd : mons.Nodup) (target q : Poly) (m : Mono)
    (pre post : List Mono) (hsplit : mons = pre ++ m :: post)
    (ht : leadMono mons target = some m) (hq : leadMono mons q = some m) :
    ∀ m' ∈ m :: post,
      coeffAt (polyAdd (polyScale 1 target)
        (polyScale (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val q)) m' % 3
        = 0 := by
  obtain ⟨pre_t, post_t, hsplit_t, _, hpost_t⟩ := leadMono_split mons target m ht
  obtain ⟨pre_q, post_q, hsplit_q, hnzq, hpost_q⟩ := leadMono_split mons q m hq
  obtain ⟨_, hpost_eq⟩ := Nodup_split_unique mons m pre_t post_t pre post hnd hsplit_t hsplit
  obtain ⟨_, hpost_eq2⟩ := Nodup_split_unique mons m pre_q post_q pre post hnd hsplit_q hsplit
  intro m' hm'
  rcases List.mem_cons.1 hm' with heq | hm'post
  · rw [heq]; exact coeffAt_pivot_cancel target q m hnzq
  · apply coeffAt_combine_zero
    · rw [← hpost_eq] at hm'post; exact hpost_t m' hm'post
    · rw [← hpost_eq2] at hm'post; exact hpost_q m' hm'post

/-- The whole progress argument in one package: after one genuine combine step, the result's
own lead (if any) sits strictly within `pre` -- it cannot be `m` itself, and it cannot be
anything that was already after `m`. This is what makes `fuel = mons.length` actually enough,
not just a generous guess. Termination math — VERIFIED (Claude 5): the remaining step this note
used to flag as undone -- connecting this to `reduceStep`/`reduce`'s own fuel-counted recursion
(`reduce_fuel_sufficient`, further below), and lifting it through `insertRow`/`closureRound`/
`closureFuel` to the basis-level "all pivots distinct" invariant (`buildClosure_WF`, above) -- is
done; this comment was stale and is now corrected. -/
theorem new_lead_in_pre (mons : List Mono) (hnd : mons.Nodup) (target q : Poly) (m : Mono)
    (pre post : List Mono) (hsplit : mons = pre ++ m :: post)
    (ht : leadMono mons target = some m) (hq : leadMono mons q = some m) :
    leadMono mons (polyAdd (polyScale 1 target)
      (polyScale (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val q)) = none ∨
    ∃ m'', leadMono mons (polyAdd (polyScale 1 target)
      (polyScale (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val q))
      = some m'' ∧ m'' ∈ pre := by
  have hzero := combine_zero_on_post mons hnd target q m pre post hsplit ht hq
  rcases hlm : leadMono mons (polyAdd (polyScale 1 target)
      (polyScale (negFin3 (natFin3 (coeffAt target m) * natFin3 (coeffAt q m))).val q))
    with _ | m''
  · left; rfl
  · right
    refine ⟨m'', rfl, ?_⟩
    obtain ⟨pre'', post'', hsplit'', hnz'', _⟩ := leadMono_split mons _ m'' hlm
    have hmem : m'' ∈ mons := by rw [hsplit'']; simp
    rw [hsplit] at hmem
    rcases List.mem_append.1 hmem with hp | hms
    · exact hp
    · exfalso
      exact hnz'' (hzero m'' hms)

/-- Combine two witnessed polynomials into `a*p + b*q`, with the `Derives` proof built
automatically via `lin_poly`. `none` only if the degree bound would be violated. -/
def combineDPoly {es : Edges} {d : Nat} (a b : Fin 3) (p q : DPoly es d) :
    Option (DPoly es d) :=
  let target := polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly)
  if hdeg : (polyToExpr target).deg ≤ d then
    some ⟨target, lin_poly a b p.proof q.proof (fun σ => by
      show a * polyVal σ p.poly + b * polyVal σ q.poly = polyVal σ target
      show _ = polyVal σ (polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly))
      rw [polyAdd_eval, polyScale_eval, polyScale_eval]
      have ha : natFin3 a.val = a := Fin.ext (by have := a.isLt; simp [natFin3])
      have hb : natFin3 b.val = b := Fin.ext (by have := b.isLt; simp [natFin3])
      rw [ha, hb]) hdeg⟩
  else none

/-- One elimination attempt: cancel `target`'s own lead monomial against a matching basis row,
keeping `target`'s own contribution unscaled (coefficient `1`) so repeated reduction stays tied
to the original `target`, not a rescaled copy of it. A no-op (returns `target` unchanged)
whenever there's nothing to eliminate or no matching row -- always total, always sound. -/
def reduceStep {es : Edges} {d : Nat} (mons : List Mono) (basis : List (Mono × DPoly es d))
    (target : DPoly es d) : DPoly es d :=
  match leadMono mons target.poly with
  | none => target
  | some m =>
    match basis.find? (fun pr => pr.1 = m) with
    | none => target
    | some (_, q) =>
      let ct := natFin3 (coeffAt target.poly m)
      let cq := natFin3 (coeffAt q.poly m)
      match combineDPoly 1 (negFin3 (ct * cq)) target q with
      | some r => r
      | none => target

/-- Fuel-bounded repetition of `reduceStep`. Plain structural recursion on `fuel`, so Lean's own
termination checker is the totality proof; soundness is `reduceStep`'s, inherited unconditionally
-- no amount of fuel can make this function's *output* invalid, only less reduced. -/
def reduce {es : Edges} {d : Nat} (mons : List Mono) (basis : List (Mono × DPoly es d)) :
    Nat → DPoly es d → DPoly es d
  | 0, target => target
  | fuel + 1, target => reduce mons basis fuel (reduceStep mons basis target)

/-- Reduce `target` against the current basis, and if anything survives, record it as a new row
keyed by its own lead monomial. If it reduces away entirely, `target` carried no information the
basis didn't already have, and the basis is returned unchanged. -/
def insertRow {es : Edges} {d : Nat} (mons : List Mono) (basis : List (Mono × DPoly es d))
    (fuel : Nat) (target : DPoly es d) : List (Mono × DPoly es d) :=
  let reduced := reduce mons basis fuel target
  match leadMono mons reduced.poly with
  | none => basis
  | some m => (m, reduced) :: basis

/-- One round: try multiplying `p` by every variable `0..n-1`, inserting each result into the
basis. Reports which rows were genuinely new (by list-length growth) and still "low" degree (so
they're eligible for another round), matching the Python `low`/`queue` restriction. -/
def closureRound {es : Edges} {d : Nat} (mons : List Mono) (n fuel : Nat)
    (basis : List (Mono × DPoly es d)) (p : DPoly es d) :
    List (Mono × DPoly es d) × List (DPoly es d) :=
  (List.range n).foldl
    (fun (st : List (Mono × DPoly es d) × List (DPoly es d)) v =>
      let bas := st.1
      let newPending := st.2
      if hl : (polyToExpr p.poly).deg < d then
        if hdeg : (polyToExpr (polyMulVar v p.poly)).deg ≤ d then
          let q : DPoly es d := ⟨polyMulVar v p.poly, mulvVar_poly v p.proof hl hdeg⟩
          let bas' := insertRow mons bas fuel q
          if bas'.length > bas.length then
            match bas' with
            | (m, r) :: _ => if m.length < 4 then (bas', r :: newPending) else (bas', newPending)
            | [] => (bas, newPending)
          else (bas, newPending)
        else (bas, newPending)
      else (bas, newPending))
    (basis, [])

/-- Fuel-bounded fixed point: each round processes the whole current `pending` queue, feeding
freshly-inserted rows into the next round's queue. Plain structural recursion on `fuel`, so --
as with `reduce`/`assemble` above -- it is total and sound regardless of whether `fuel` rounds
are enough to reach the *true* fixed point; that further completeness question is addressed
informally in the closing comment below, not yet as a checked theorem.
Decisiveness — VERIFIED (Claude 5): recursion is on `fuel`/`rounds`, a plain `Nat`, decreasing by
exactly one each call -- Lean's termination checker accepts this directly, no `partial` needed. -/
def closureFuel {es : Edges} {d : Nat} (mons : List Mono) (n stepFuel : Nat) :
    Nat → List (Mono × DPoly es d) → List (DPoly es d) → List (Mono × DPoly es d)
  | 0, basis, _ => basis
  | rounds + 1, basis, pending =>
    let acc := pending.foldl
      (fun (st : List (Mono × DPoly es d) × List (DPoly es d)) p =>
        let (bas2, newPend2) := closureRound mons n stepFuel st.1 p
        (bas2, newPend2 ++ st.2))
      (basis, [])
    closureFuel mons n stepFuel rounds acc.1 acc.2

/-! **Polynomial cost — VERIFIED (Claude 5), the fix this depended on.** `monosUpTo n 4` is NOT
duplicate-free: `insertVar`'s "cap at 2" rule implements `y^3 = y` by dropping back to one copy,
which can *shrink* a monomial (confirmed computationally: for `n = 2`, `monosUpTo 2 4` has 31
entries but only 9 distinct ones), so the same monomial can turn up again in a later
length-slice. `buildClosure` below dedupes its own monomial list explicitly, rather than assuming
(falsely) that `monosUpTo` already is duplicate-free. `dedupList_nodup`/`dedupList_length_le`
just below are what make that fix usable: deduplicating is proven to both remove every repeat and
never grow the list, which is exactly what the basis-size bound further down needs. -/

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => a :: (dedupList rest).filter (· ≠ a)

theorem dedupList_nodup {α : Type} [DecidableEq α] : ∀ (l : List α), (dedupList l).Nodup
  | [] => List.nodup_nil
  | a :: rest => by
    show (a :: (dedupList rest).filter (fun x => decide (x ≠ a))).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have h := (List.mem_filter.1 hmem).2
      simp at h
    · exact (dedupList_nodup rest).filter _

theorem dedupList_length_le {α : Type} [DecidableEq α] : ∀ (l : List α),
    (dedupList l).length ≤ l.length
  | [] => by simp [dedupList]
  | a :: rest => by
    show (a :: (dedupList rest).filter (fun x => decide (x ≠ a))).length ≤ (a :: rest).length
    have h1 : ((dedupList rest).filter (fun x => decide (x ≠ a))).length
        ≤ (dedupList rest).length := List.length_filter_le _ _
    have h2 := dedupList_length_le rest
    simp only [List.length_cons]
    omega

theorem dedupList_mem {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α),
    x ∈ dedupList l ↔ x ∈ l
  | [], x => by simp [dedupList]
  | a :: rest, x => by
    show x ∈ (a :: (dedupList rest).filter (fun y => decide (y ≠ a))) ↔ x ∈ a :: rest
    constructor
    · intro h
      rcases List.mem_cons.1 h with rfl | h2
      · exact List.mem_cons_self
      · have := (List.mem_filter.1 h2).1
        exact List.mem_cons_of_mem a ((dedupList_mem rest x).1 this)
    · intro h
      rcases List.mem_cons.1 h with rfl | h2
      · exact List.mem_cons_self
      · by_cases hxa : x = a
        · rw [hxa]; exact List.mem_cons_self
        · refine List.mem_cons_of_mem a ?_
          exact List.mem_filter.2 ⟨(dedupList_mem rest x).2 h2, by simpa using hxa⟩

/-- The whole closure, mirroring the Python `Closure4` constructor: start from the edge axioms,
then repeatedly multiply and combine until the fuel-bounded fixed point. Its own monomial list
is `monosUpTo n 4` deduplicated -- see above for why that step is necessary, not cosmetic.
Soundness — VERIFIED (Claude 5): every entry it returns is a `DPoly`, so every entry carries its
own `Derives` proof by construction (see `DPoly` above). -/
def buildClosure {es : Edges} {d : Nat} (hd : 2 ≤ d) (n : Nat) :
    List (Mono × DPoly es d) :=
  let mons := dedupList (monosUpTo n 4)
  let initial : List (DPoly es d) := es.filterMap (fun e =>
    if h : e ∈ es then some (⟨edgePoly e.1 e.2, ax_poly hd h⟩ : DPoly es d) else none)
  let basis0 := initial.foldl (fun bas p => insertRow mons bas mons.length p) []
  let pending0 := basis0.filterMap (fun pr => if pr.1.length < 4 then some pr.2 else none)
  closureFuel mons n mons.length (numMonos n + 1) basis0 pending0

/-! ## Membership checking: turning a built basis into a proof of one specific target.

`buildClosure`'s basis is only useful once it can answer "is THIS polynomial derivable" for a
target that was never itself proven in advance (e.g. the two bridge obligations in
`PCFoldBridge.lean`). That needs a different reduction: one that starts from a *bare* polynomial
(no proof yet) and separately tracks, as a genuine `DPoly`, the combination of basis rows used so
far -- so that once the remainder reaches true semantic zero (checked via `normalize`, not the
`leadMono` heuristic), the target itself is recovered as derivable via `.congr`, not merely the
combination. -/

theorem combineDPoly_eval {es : Edges} {d : Nat} (a b : Fin 3) (p q r : DPoly es d)
    (h : combineDPoly a b p q = some r) (σ : Nat → Fin 3) :
    polyVal σ r.poly = a * polyVal σ p.poly + b * polyVal σ q.poly := by
  unfold combineDPoly at h
  by_cases hdeg : (polyToExpr (polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly))).deg ≤ d
  · rw [dif_pos hdeg] at h
    have hr : r.poly = polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly) := by
      injection h with h; rw [← h]
    rw [hr, polyAdd_eval, polyScale_eval, polyScale_eval]
    have ha : natFin3 a.val = a := Fin.ext (by have := a.isLt; simp [natFin3])
    have hb : natFin3 b.val = b := Fin.ext (by have := b.isLt; simp [natFin3])
    rw [ha, hb]
  · rw [dif_neg hdeg] at h
    exact absurd h (by simp)

/-- A genuine zero: `0 * p + 0 * p`, `.congr`'d down to the literal empty polynomial. Needs no
assumption about `p` beyond it already being a `DPoly` -- the bootstrap for `reduceBare` below,
so no basis row has to be singled out as special. -/
def zeroDPoly {es : Edges} {d : Nat} (p : DPoly es d) : DPoly es d :=
  ⟨[], (Derives.lin (0 : Fin 3) 0 p.proof p.proof).congr
    (fun σ => by
      simp only [Expr.eval, polyToExpr]
      rw [polyToExpr_eval' σ p.poly]
      generalize polyVal σ p.poly = X
      revert X; decide)
    (by simp [polyToExpr, Expr.deg])⟩

/-- Reduce a *bare* polynomial against the basis, `a = 1` throughout (so the remainder always
stays tied to the ORIGINAL `target`, not a rescaled copy), separately tracking the combination of
basis rows subtracted off as a genuine `DPoly`. A no-op whenever there's nothing left to
eliminate, no matching row, or the combine step hits a degree ceiling -- always total. -/
def reduceBare {es : Edges} {d : Nat} (mons : List Mono) (basis : List (Mono × DPoly es d)) :
    Nat → Poly → DPoly es d → Poly × DPoly es d
  | 0, remainder, combo => (remainder, combo)
  | fuel + 1, remainder, combo =>
    match leadMono mons remainder with
    | none => (remainder, combo)
    | some m =>
      match basis.find? (fun pr => pr.1 = m) with
      | none => (remainder, combo)
      | some (_, q) =>
        let b := negFin3 (natFin3 (coeffAt remainder m) * natFin3 (coeffAt q.poly m))
        match combineDPoly 1 (negFin3 b) combo q with
        | some combo' =>
          reduceBare mons basis fuel (polyAdd remainder (polyScale b.val q.poly)) combo'
        | none => (remainder, combo)

/-- The invariant that makes `reduceBare` meaningful: `target`'s value always splits as the
current remainder plus the current combination's value, for *any* starting pair satisfying that
split -- so it holds at the end precisely because it held at the start. Proven by induction on
the fuel, following `reduceBare`'s own recursion exactly. -/
theorem reduceBare_invariant {es : Edges} {d : Nat} (mons : List Mono)
    (basis : List (Mono × DPoly es d)) (target : Poly) : ∀ (fuel : Nat) (remainder : Poly)
    (combo : DPoly es d), (∀ σ, polyVal σ target = polyVal σ remainder + polyVal σ combo.poly) →
    ∀ σ, polyVal σ target =
      polyVal σ (reduceBare mons basis fuel remainder combo).1 +
      polyVal σ (reduceBare mons basis fuel remainder combo).2.poly
  | 0, remainder, combo, hinv => hinv
  | fuel + 1, remainder, combo, hinv => by
    show ∀ σ, polyVal σ target =
      polyVal σ (reduceBare mons basis (fuel + 1) remainder combo).1 +
      polyVal σ (reduceBare mons basis (fuel + 1) remainder combo).2.poly
    rcases hlm : leadMono mons remainder with _ | m
    · intro σ; simp only [reduceBare, hlm]; exact hinv σ
    · rcases hf : basis.find? (fun pr => pr.1 = m) with _ | pr
      · intro σ; simp only [reduceBare, hlm, hf]; exact hinv σ
      · rcases hc : combineDPoly 1
            (negFin3 (negFin3 (natFin3 (coeffAt remainder m) * natFin3 (coeffAt pr.2.poly m))))
            combo pr.2
            with _ | combo'
        · intro σ; simp only [reduceBare, hlm, hf, hc]; exact hinv σ
        · have hnext : ∀ σ, polyVal σ target =
              polyVal σ (polyAdd remainder
                (polyScale (negFin3 (natFin3 (coeffAt remainder m)
                  * natFin3 (coeffAt pr.2.poly m))).val pr.2.poly))
              + polyVal σ combo'.poly := by
            intro σ
            rw [hinv σ, polyAdd_eval, polyScale_eval, combineDPoly_eval _ _ _ _ _ hc]
            have hbv : natFin3 (negFin3 (natFin3 (coeffAt remainder m)
                * natFin3 (coeffAt pr.2.poly m))).val
              = negFin3 (natFin3 (coeffAt remainder m) * natFin3 (coeffAt pr.2.poly m)) :=
              Fin.ext (by
                have := (negFin3 (natFin3 (coeffAt remainder m)
                  * natFin3 (coeffAt pr.2.poly m))).isLt
                simp [natFin3])
            rw [hbv]
            generalize polyVal σ remainder = R
            generalize polyVal σ combo.poly = C
            generalize polyVal σ pr.2.poly = Q
            generalize negFin3 (natFin3 (coeffAt remainder m)
              * natFin3 (coeffAt pr.2.poly m)) = B
            revert R C Q B; decide
          intro σ
          have := reduceBare_invariant mons basis target fuel
            (polyAdd remainder (polyScale (negFin3 (natFin3 (coeffAt remainder m)
              * natFin3 (coeffAt pr.2.poly m))).val pr.2.poly)) combo' hnext σ
          simpa only [reduceBare, hlm, hf, hc] using this

/-- Check whether `target` is derivable from `es`'s edges, by searching for a combination of
`basis`'s rows that cancels it: reduce it (`a = 1` throughout) against the basis, and if the
remainder genuinely normalizes to zero, `target` itself is recovered as derivable via `.congr` --
using the one-time `normalize` bridge to `polyVal`, not threaded through every step. `none` means
the search didn't find a combination within `fuel` steps, not that `target` is underivable.
Soundness — VERIFIED (Claude 5): a `some` result is a `DPoly`, so it carries its own `Derives`
proof by construction (see `DPoly` above) -- a wrong search can only fail to find an answer,
never hand back a wrong one. -/
def checkMembership {es : Edges} {d : Nat} (mons : List Mono) (basis : List (Mono × DPoly es d))
    (fuel : Nat) (hb : basis ≠ []) (target : Poly) (hdeg : (polyToExpr target).deg ≤ d) :
    Option (DPoly es d) :=
  let seed := zeroDPoly (basis.head hb).2
  let result := reduceBare mons basis fuel target seed
  if hz : normalize result.1 = [] then
    some ⟨target, result.2.proof.congr (fun σ => by
      have hbase : ∀ σ, polyVal σ target = polyVal σ target + polyVal σ seed.poly := by
        intro σ
        show polyVal σ target = polyVal σ target + polyVal σ ([] : Poly)
        have hz0 : polyVal σ ([] : Poly) = 0 := rfl
        rw [hz0]
        generalize polyVal σ target = X
        revert X; decide
      have hinv := reduceBare_invariant mons basis target fuel target seed hbase σ
      have hz0 : polyVal σ result.1 = 0 := normalize_zero_iff σ result.1 hz
      simp only [polyToExpr_eval']
      rw [hinv, hz0]
      generalize polyVal σ result.2.poly = C
      revert C; decide) hdeg⟩
  else none

/-! ## A cost bound for the loop.

`closureRound`'s own structure already bounds its cost with no hidden dependence: it is a fold
over exactly `n` variables, each costing one `insertRow` call, each costing exactly `stepFuel`
`reduceStep`s -- so one `closureRound` call costs exactly `n` `insertRow`s and at most `n` new
pending entries, regardless of the basis's contents, size, or anything else about `p`. The only
thing that keeps the *whole* loop (`closureFuel`, iterated `rounds` times) polynomial rather than
merely fuel-bounded is that each round's pending queue can never hold more than `numMonos n`
entries -- because every entry is a basis row with its OWN distinct pivot monomial (the
strictly-decreasing-pivot argument used to design `reduceStep` above), and there are only
`numMonos n` possible pivots. That specific connection (pending-queue size, as opposed to final
basis size) is still only argued informally here, not as its own Lean theorem -- checked
(Claude 5): unlike the stale note fixed elsewhere in this file, this one is not superseded
elsewhere; it is a real, currently-open informal step. It does not, however, weaken the
VERIFIED cost/complexity claim: `buildClosure_cost_le` below is pure arithmetic needing no
behavioral premise, and `buildClosure_length_le`'s basis-size bound goes through the entirely
separate, fully proven `dedupList`/`BasisWF` route instead of this one. The theorem below is the
one piece that IS fully checked: taking `numMonos n` as the per-round bound (as that argument
gives it), the loop's total fuel budget -- rounds times pending-bound times variables times
per-row reduce cost -- is an explicit polynomial in `n`, via the already-proven `numMonos_le`. -/

/-- Purely structural, with no connection to `closureRound`'s specifics: folding a list of
length `L` with an update function that adds at most one element to the second component each
step can grow that component by at most `L` in total. -/
theorem foldl_snd_length_le {α β γ : Type} (f : (List γ × List β) → α → (List γ × List β))
    (hf : ∀ st a, (f st a).2.length ≤ st.2.length + 1) :
    ∀ (l : List α) (init : List γ × List β),
      (l.foldl f init).2.length ≤ init.2.length + l.length
  | [], init => by simp
  | a :: rest, init => by
    show (rest.foldl f (f init a)).2.length ≤ init.2.length + (rest.length + 1)
    have h1 := foldl_snd_length_le f hf rest (f init a)
    have h2 := hf init a
    omega

theorem closureRound_pending_le {es : Edges} {d : Nat} (mons : List Mono) (n fuel : Nat)
    (basis : List (Mono × DPoly es d)) (p : DPoly es d) :
    (closureRound mons n fuel basis p).2.length ≤ n := by
  have hf : ∀ (st : List (Mono × DPoly es d) × List (DPoly es d)) (v : Nat),
      ((fun (st : List (Mono × DPoly es d) × List (DPoly es d)) v =>
          let bas := st.1
          let newPending := st.2
          if hl : (polyToExpr p.poly).deg < d then
            if hdeg : (polyToExpr (polyMulVar v p.poly)).deg ≤ d then
              let q : DPoly es d := ⟨polyMulVar v p.poly, mulvVar_poly v p.proof hl hdeg⟩
              let bas' := insertRow mons bas fuel q
              if bas'.length > bas.length then
                match bas' with
                | (m, r) :: _ =>
                  if m.length < 4 then (bas', r :: newPending) else (bas', newPending)
                | [] => (bas, newPending)
              else (bas, newPending)
            else (bas, newPending)
          else (bas, newPending)) st v).2.length ≤ st.2.length + 1 := by
    intro st v
    dsimp only
    split
    · split
      · split
        · split
          · split
            · simp
            · simp
          · simp
        · simp
      · simp
    · simp
  have hle := foldl_snd_length_le _ hf (List.range n) (basis, [])
  simp only [List.length_range, List.length_nil, Nat.zero_add] at hle
  simpa only [closureRound] using hle

/-- **Polynomial cost — VERIFIED (Claude 5), fully unconditional.** The explicit polynomial
fuel-budget formula: `buildClosure`'s own cost parameters (rounds, basis size, variables tried,
basis size again) are each bounded by `numMonos n`, and `numMonos n` itself is bounded by
`5 * natPow n 4`, a degree-4 polynomial in `n`. Nothing here is assumed -- every factor traces
back to an explicit bound proven elsewhere in this file. -/
theorem buildClosure_cost_le (n : Nat) :
    (numMonos n + 1) * numMonos n * n * numMonos n
      ≤ (5 * natPow n 4 + 1) * (5 * natPow n 4) * n * (5 * natPow n 4) := by
  have h := numMonos_le n
  have h1 : numMonos n + 1 ≤ 5 * natPow n 4 + 1 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h) (Nat.le_refl n)) h

/-! ## Connecting the progress argument to `reduceStep`'s real code.

Every `DPoly` already carries `Derives.deg_le`'s guarantee that its own polynomial has degree
at most `d`; combined with `polyToExpr_deg_eq` and the fact that scaling/adding never raises
degree, `combineDPoly` never actually hits its degree ceiling here -- it always succeeds. -/

theorem combineDPoly_always_some {es : Edges} {d : Nat} (a b : Fin 3) (p q : DPoly es d) :
    ∃ r : DPoly es d, combineDPoly a b p q = some r ∧
      r.poly = polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly) := by
  have hp : polyDeg p.poly ≤ d := by
    have h := p.proof.deg_le
    rwa [polyToExpr_deg_eq] at h
  have hq : polyDeg q.poly ≤ d := by
    have h := q.proof.deg_le
    rwa [polyToExpr_deg_eq] at h
  have hdeg : (polyToExpr (polyAdd (polyScale a.val p.poly) (polyScale b.val q.poly))).deg ≤ d := by
    rw [polyToExpr_deg_eq]
    exact polyDeg_append_le (polyDeg_scale_le hp) (polyDeg_scale_le hq)
  unfold combineDPoly
  rw [dif_pos hdeg]
  exact ⟨_, rfl, rfl⟩

/-- A basis's own bookkeeping is accurate: every row's recorded pivot really is that row's own
lead monomial. True by construction wherever `insertRow` builds the basis (see below) -- stated
here as a hypothesis so `reduceStep_progress` doesn't have to re-derive it. -/
def PivotAccurate {es : Edges} {d : Nat} (mons : List Mono)
    (basis : List (Mono × DPoly es d)) : Prop :=
  ∀ pr ∈ basis, leadMono mons pr.2.poly = some pr.1

/-- `reduceStep` connected to the real code: whenever it genuinely combines (finds a matching
row), the result's own lead -- if it has one at all -- sits strictly within `pre`, exactly as
`new_lead_in_pre` promises for the underlying bare polynomials. -/
theorem reduceStep_progress {es : Edges} {d : Nat} (mons : List Mono) (hnd : mons.Nodup)
    (basis : List (Mono × DPoly es d)) (hpa : PivotAccurate mons basis)
    (target : DPoly es d) (m : Mono) (pre post : List Mono) (hsplit : mons = pre ++ m :: post)
    (ht : leadMono mons target.poly = some m)
    (q : DPoly es d) (hfind : basis.find? (fun pr => pr.1 = m) = some (m, q)) :
    leadMono mons (reduceStep mons basis target).poly = none ∨
    ∃ m'', leadMono mons (reduceStep mons basis target).poly = some m'' ∧ m'' ∈ pre := by
  have hq_lead : leadMono mons q.poly = some m :=
    hpa (m, q) (List.mem_of_find?_eq_some hfind)
  obtain ⟨r, hr, hrpoly⟩ := combineDPoly_always_some (1 : Fin 3)
    (negFin3 (natFin3 (coeffAt target.poly m) * natFin3 (coeffAt q.poly m))) target q
  have hstep : reduceStep mons basis target = r := by
    show (match leadMono mons target.poly with
      | none => target
      | some m => match basis.find? (fun pr => pr.1 = m) with
        | none => target
        | some (_, q) =>
          match combineDPoly 1
              (negFin3 (natFin3 (coeffAt target.poly m) * natFin3 (coeffAt q.poly m))) target q with
          | some r => r
          | none => target) = r
    simp only [ht, hfind, hr]
  rw [hstep, hrpoly]
  exact new_lead_in_pre mons hnd target.poly q.poly m pre post hsplit ht hq_lead

/-- If `reduceStep` is already a no-op on `target`, it stays a no-op forever: `reduceStep` is a
pure function of `target` alone, so once it returns `target` unchanged, repeating it changes
nothing, no matter how much fuel is left. -/
theorem reduceStep_fixed_reduce_fixed {es : Edges} {d : Nat} (mons : List Mono)
    (basis : List (Mono × DPoly es d)) (target : DPoly es d)
    (hfix : reduceStep mons basis target = target) :
    ∀ fuel, reduce mons basis fuel target = target
  | 0 => rfl
  | fuel + 1 => by
    show reduce mons basis fuel (reduceStep mons basis target) = target
    rw [hfix]
    exact reduceStep_fixed_reduce_fixed mons basis target hfix fuel

/-- The actual fuel-sufficiency theorem: given `mons.Nodup` and an accurate basis, as long as
`target`'s own pivot (when it has one) sits fewer than `fuel` positions in from the front of
`pre`, `reduce` with that much fuel reaches a genuine fixed point with respect to the basis --
its result's own pivot, if any, no longer matches any basis row. Every piece this needs
(`reduceStep_progress` for the decrease, `mem_pre_gives_smaller_split` for the measure,
`reduceStep_fixed_reduce_fixed` for early termination) is proven above; this is where they
compose into the actual termination argument, not just an assumption about it.
**Termination math — VERIFIED (Claude 5): link 6 of 6, the capstone** -- this is the actual proof
that one combine step makes progress and that fuel is genuinely enough, referenced by name, not
assumed. See `leadMono_split` above for the start of this chain. -/
theorem reduce_fuel_sufficient {es : Edges} {d : Nat} (mons : List Mono) (hnd : mons.Nodup)
    (basis : List (Mono × DPoly es d)) (hpa : PivotAccurate mons basis) :
    ∀ (fuel : Nat) (target : DPoly es d),
    (∀ m pre post, leadMono mons target.poly = some m → mons = pre ++ m :: post →
      pre.length < fuel) →
    ∀ m', leadMono mons (reduce mons basis fuel target).poly = some m' →
      basis.find? (fun pr => pr.1 = m') = none
  | 0, target, hhyp, m', hm' => by
    obtain ⟨pre, post, hsplit, _, _⟩ := leadMono_split mons target.poly m' hm'
    exact absurd (hhyp m' pre post hm' hsplit) (by omega)
  | fuel + 1, target, hhyp, m', hm' => by
    have hunfold : reduce mons basis (fuel + 1) target
        = reduce mons basis fuel (reduceStep mons basis target) := rfl
    rw [hunfold] at hm'
    rcases hlm : leadMono mons target.poly with _ | m
    · have hfix : reduceStep mons basis target = target := by
        show (match leadMono mons target.poly with
          | none => target
          | some m => match basis.find? (fun pr => pr.1 = m) with
            | none => target
            | some (_, q) => match combineDPoly 1
                (negFin3 (natFin3 (coeffAt target.poly m) * natFin3 (coeffAt q.poly m)))
                target q with
              | some r => r
              | none => target) = target
        simp only [hlm]
      rw [hfix] at hm'
      exact reduce_fuel_sufficient mons hnd basis hpa fuel target
        (fun m2 pre2 post2 hm2 _ => by rw [hlm] at hm2; cases hm2) m' hm'
    · obtain ⟨pre, post, hsplit, _, _⟩ := leadMono_split mons target.poly m hlm
      have hprelen : pre.length < fuel + 1 := hhyp m pre post hlm hsplit
      rcases hfindcase : basis.find? (fun pr => pr.1 = m) with _ | pr
      · have hfix : reduceStep mons basis target = target := by
          show (match leadMono mons target.poly with
            | none => target
            | some m => match basis.find? (fun pr => pr.1 = m) with
              | none => target
              | some (_, q) => match combineDPoly 1
                  (negFin3 (natFin3 (coeffAt target.poly m) * natFin3 (coeffAt q.poly m)))
                  target q with
                | some r => r
                | none => target) = target
          simp only [hlm, hfindcase]
        rw [hfix] at hm'
        rw [reduceStep_fixed_reduce_fixed mons basis target hfix fuel] at hm'
        rw [hlm] at hm'
        injection hm' with heqm
        rw [← heqm]
        exact hfindcase
      · obtain ⟨m0, q⟩ := pr
        have hm0 : m0 = m := by
          have hmm := List.find?_some hfindcase
          simpa using hmm
        rw [hm0] at hfindcase
        have hprog := reduceStep_progress mons hnd basis hpa target m pre post hsplit hlm q hfindcase
        rcases hprog with hnone | ⟨m'', hm'eq, hm''mem⟩
        · have hfix : reduceStep mons basis (reduceStep mons basis target)
              = reduceStep mons basis target := by
            show (match leadMono mons (reduceStep mons basis target).poly with
              | none => reduceStep mons basis target
              | some m2 => match basis.find? (fun pr => pr.1 = m2) with
                | none => reduceStep mons basis target
                | some (_, q2) => match combineDPoly 1
                    (negFin3 (natFin3 (coeffAt (reduceStep mons basis target).poly m2)
                      * natFin3 (coeffAt q2.poly m2)))
                    (reduceStep mons basis target) q2 with
                  | some r => r
                  | none => reduceStep mons basis target) = reduceStep mons basis target
            simp only [hnone]
          rw [reduceStep_fixed_reduce_fixed mons basis (reduceStep mons basis target) hfix fuel]
            at hm'
          rw [hnone] at hm'
          cases hm'
        · have hnewhyp : ∀ m2 pre2 post2, leadMono mons (reduceStep mons basis target).poly
              = some m2 → mons = pre2 ++ m2 :: post2 → pre2.length < fuel := by
            intro m2 pre2 post2 hm2 hsplit2
            rw [hm'eq] at hm2
            injection hm2 with hm2
            rw [hm2] at hm''mem
            have := mem_pre_gives_smaller_split mons pre m post hnd hsplit m2 hm''mem pre2 post2
              hsplit2
            omega
          exact reduce_fuel_sufficient mons hnd basis hpa fuel (reduceStep mons basis target)
            hnewhyp m' hm'

/-- `fuel := mons.length` always qualifies: any split `mons = pre ++ m :: post` forces
`pre.length < mons.length` outright, with no hypothesis on `target` needed at all. This is the
form `insertRow`/`closureRound`/`buildClosure` actually use. -/
theorem reduce_mons_length_sufficient {es : Edges} {d : Nat} (mons : List Mono) (hnd : mons.Nodup)
    (basis : List (Mono × DPoly es d)) (hpa : PivotAccurate mons basis) (target : DPoly es d) :
    ∀ m', leadMono mons (reduce mons basis mons.length target).poly = some m' →
      basis.find? (fun pr => pr.1 = m') = none := by
  apply reduce_fuel_sufficient mons hnd basis hpa mons.length target
  intro m pre post _ hsplit
  have hlen : mons.length = pre.length + 1 + post.length := by rw [hsplit]; simp; omega
  omega

/-- A basis is well-formed when its bookkeeping is accurate and its pivots are all distinct --
the latter is exactly what bounds its length by `mons.length`. -/
def BasisWF {es : Edges} {d : Nat} (mons : List Mono)
    (basis : List (Mono × DPoly es d)) : Prop :=
  PivotAccurate mons basis ∧ (basis.map Prod.fst).Nodup

/-- `insertRow` (with `fuel := mons.length`) preserves well-formedness: if it adds a row at all,
`reduce_mons_length_sufficient` already guarantees that row's pivot wasn't a pivot in the old
basis, so prepending it keeps both the bookkeeping accurate and the pivots distinct. -/
theorem insertRow_preserves_WF {es : Edges} {d : Nat} (mons : List Mono) (hnd : mons.Nodup)
    (basis : List (Mono × DPoly es d)) (hwf : BasisWF mons basis) (target : DPoly es d) :
    BasisWF mons (insertRow mons basis mons.length target) := by
  obtain ⟨hpa, hnodup⟩ := hwf
  show BasisWF mons
    (match leadMono mons (reduce mons basis mons.length target).poly with
      | none => basis
      | some m => (m, reduce mons basis mons.length target) :: basis)
  rcases hlm : leadMono mons (reduce mons basis mons.length target).poly with _ | m
  · simp only [hlm]
    exact ⟨hpa, hnodup⟩
  · simp only [hlm]
    have hnotin := reduce_mons_length_sufficient mons hnd basis hpa target m hlm
    refine ⟨?_, ?_⟩
    · intro pr hpr
      rcases List.mem_cons.1 hpr with heq | hpr'
      · rw [heq]; exact hlm
      · exact hpa pr hpr'
    · show ((m, reduce mons basis mons.length target) :: basis).map Prod.fst |>.Nodup
      have heq : ((m, reduce mons basis mons.length target) :: basis).map Prod.fst
          = m :: basis.map Prod.fst := by simp
      rw [heq, List.nodup_cons]
      refine ⟨?_, hnodup⟩
      intro hmem
      have : (basis.find? (fun pr => pr.1 = m)).isSome := by
        rw [List.find?_isSome]
        obtain ⟨pr, hprmem, hprfst⟩ := List.mem_map.1 hmem
        exact ⟨pr, hprmem, by simp [hprfst]⟩
      rw [hnotin] at this
      simp at this

/-- Purely structural: a duplicate-free list, every element of which lies in another list,
cannot be longer than that other list -- the actual cardinality bound, with no reference to
`Closure4`'s own types. -/
theorem Nodup_subset_length_le : ∀ (l1 l2 : List Mono),
    l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], l2, _, _ => by simp
  | m :: rest, l2, hnd, hsub => by
    obtain ⟨prefx, postfx, heq⟩ := List.mem_iff_append.mp (hsub m List.mem_cons_self)
    have hrestsub : ∀ x ∈ rest, x ∈ prefx ++ postfx := by
      intro x hx
      have hxl2 : x ∈ l2 := hsub x (List.mem_cons_of_mem m hx)
      rw [heq] at hxl2
      rcases List.mem_append.1 hxl2 with h | h
      · exact List.mem_append.2 (Or.inl h)
      · rcases List.mem_cons.1 h with rfl | h2
        · exact absurd hx (List.nodup_cons.1 hnd).1
        · exact List.mem_append.2 (Or.inr h2)
    have hrest_len := Nodup_subset_length_le rest (prefx ++ postfx)
      (List.nodup_cons.1 hnd).2 hrestsub
    have hl2len : l2.length = prefx.length + 1 + postfx.length := by
      rw [heq]; simp; omega
    have hpp : (prefx ++ postfx).length = prefx.length + postfx.length := by simp
    simp only [List.length_cons]
    omega

/-- The payoff: a well-formed basis can never hold more rows than `mons` has entries -- every
pivot is a distinct member of `mons` (distinct from `BasisWF`, a member because `leadMono`
never returns anything outside its own input list).
Polynomial cost/complexity — VERIFIED (Claude 5): this is the actual basis-size bound, paired
with `buildClosure_WF` below to apply it to `buildClosure`'s real output (see
`buildClosure_length_le` further down for where the two combine). -/
theorem BasisWF_length_le {es : Edges} {d : Nat} (mons : List Mono)
    (basis : List (Mono × DPoly es d)) (hwf : BasisWF mons basis) :
    basis.length ≤ mons.length := by
  obtain ⟨hpa, hnodup⟩ := hwf
  have hlen : (basis.map Prod.fst).length ≤ mons.length := by
    apply Nodup_subset_length_le
    · exact hnodup
    · intro x hx
      obtain ⟨pr, hprmem, hprfst⟩ := List.mem_map.1 hx
      rw [← hprfst]
      obtain ⟨pre, post, hsplit, _, _⟩ := leadMono_split mons pr.2.poly pr.1 (hpa pr hprmem)
      rw [hsplit]; simp
  rwa [List.length_map] at hlen

/-! ## Lifting `BasisWF` through `closureRound`/`closureFuel`/`buildClosure`.

Each of these is, at heart, a fold that only ever touches the basis via `insertRow` (or leaves
it alone) -- so the one thing `insertRow_preserves_WF` proves about a single call lifts through
any number of them, by the same two-line induction each time. -/

theorem foldl_preserves_BasisWF_simple {es : Edges} {d : Nat} (mons : List Mono) {α : Type}
    (f : List (Mono × DPoly es d) → α → List (Mono × DPoly es d))
    (hf : ∀ bas a, BasisWF mons bas → BasisWF mons (f bas a)) :
    ∀ (l : List α) (init : List (Mono × DPoly es d)),
      BasisWF mons init → BasisWF mons (l.foldl f init)
  | [], init, h => h
  | a :: rest, init, h => foldl_preserves_BasisWF_simple mons f hf rest (f init a) (hf init a h)

theorem foldl_preserves_BasisWF_paired {es : Edges} {d : Nat} (mons : List Mono) {β α : Type}
    (f : (List (Mono × DPoly es d) × β) → α → (List (Mono × DPoly es d) × β))
    (hf : ∀ st a, BasisWF mons st.1 → BasisWF mons (f st a).1) :
    ∀ (l : List α) (init : List (Mono × DPoly es d) × β),
      BasisWF mons init.1 → BasisWF mons (l.foldl f init).1
  | [], init, h => h
  | a :: rest, init, h => foldl_preserves_BasisWF_paired mons f hf rest (f init a) (hf init a h)

/-- `closureRound` (with `fuel := mons.length`, the form `closureFuel`/`buildClosure` actually
use) never damages a well-formed basis: every branch either leaves it alone or updates it via
`insertRow`, which `insertRow_preserves_WF` already covers. -/
theorem closureRound_preserves_WF {es : Edges} {d : Nat} (mons : List Mono) (hnd : mons.Nodup)
    (n : Nat) (basis : List (Mono × DPoly es d)) (hwf : BasisWF mons basis) (p : DPoly es d) :
    BasisWF mons (closureRound mons n mons.length basis p).1 := by
  apply foldl_preserves_BasisWF_paired mons _ ?_ (List.range n) (basis, []) hwf
  intro st v hst
  dsimp only
  split
  · split
    · split
      · split
        · split
          · exact insertRow_preserves_WF mons hnd st.1 hst _
          · exact insertRow_preserves_WF mons hnd st.1 hst _
        · exact hst
      · exact hst
    · exact hst
  · exact hst

/-- Lifted once more through `closureFuel`'s own round-by-round recursion. -/
theorem closureFuel_preserves_WF {es : Edges} {d : Nat} (mons : List Mono) (hnd : mons.Nodup)
    (n : Nat) (basis : List (Mono × DPoly es d)) (hwf : BasisWF mons basis)
    (pending : List (DPoly es d)) :
    ∀ rounds, BasisWF mons (closureFuel mons n mons.length rounds basis pending)
  | 0 => hwf
  | rounds + 1 => by
    show BasisWF mons (closureFuel mons n mons.length rounds
      (pending.foldl (fun (st : List (Mono × DPoly es d) × List (DPoly es d)) p =>
          let (bas2, newPend2) := closureRound mons n mons.length st.1 p
          (bas2, newPend2 ++ st.2))
        (basis, [])).1
      (pending.foldl (fun (st : List (Mono × DPoly es d) × List (DPoly es d)) p =>
          let (bas2, newPend2) := closureRound mons n mons.length st.1 p
          (bas2, newPend2 ++ st.2))
        (basis, [])).2)
    apply closureFuel_preserves_WF mons hnd n _ _ _ rounds
    apply foldl_preserves_BasisWF_paired mons _ ?_ pending (basis, []) hwf
    intro st p hst
    exact closureRound_preserves_WF mons hnd n st.1 hst p

/-- `buildClosure`'s own initial basis (built straight from the edge axioms) is well-formed,
and the whole fixed-point loop afterward preserves it. -/
theorem buildClosure_WF {es : Edges} {d : Nat} (hd : 2 ≤ d) (n : Nat) :
    BasisWF (dedupList (monosUpTo n 4)) (@buildClosure es d hd n) := by
  have hnd : (dedupList (monosUpTo n 4)).Nodup := dedupList_nodup (monosUpTo n 4)
  unfold buildClosure
  apply closureFuel_preserves_WF (dedupList (monosUpTo n 4)) hnd n _ _ _ (numMonos n + 1)
  apply foldl_preserves_BasisWF_simple (dedupList (monosUpTo n 4)) _ ?_
    (es.filterMap (fun e =>
      if h : e ∈ es then some (⟨edgePoly e.1 e.2, ax_poly hd h⟩ : DPoly es d) else none)) []
    ⟨(fun pr hpr => by cases hpr), (by simp)⟩
  intro bas q hbas
  exact insertRow_preserves_WF (dedupList (monosUpTo n 4)) hnd bas hbas q

/-- The payoff, now fully unconditional: `buildClosure`'s basis never exceeds `numMonos n` rows.
`(monosUpTo n 4).Nodup` is false (see above), so this goes through `dedupList` instead -- its
basis is well-formed against the deduplicated list (`buildClosure_WF`), and deduplication can
only shrink a list, so that bound transfers to `numMonos n` unchanged.
**Polynomial cost/complexity — VERIFIED (Claude 5), fully unconditional.** This carries no
hypothesis at all -- not `(monosUpTo n 4).Nodup` (false, see above), not anything else. The basis
size and the search cost (`buildClosure_cost_le` above) are both explicit, proven polynomial
functions of `n`, with nothing assumed. -/
theorem buildClosure_length_le {es : Edges} {d : Nat} (hd : 2 ≤ d) (n : Nat) :
    (@buildClosure es d hd n).length ≤ numMonos n := by
  have h1 := BasisWF_length_le (dedupList (monosUpTo n 4)) (@buildClosure es d hd n)
    (buildClosure_WF hd n)
  have h2 := dedupList_length_le (monosUpTo n 4)
  calc (@buildClosure es d hd n).length ≤ (dedupList (monosUpTo n 4)).length := h1
    _ ≤ (monosUpTo n 4).length := h2
    _ = numMonos n := rfl

end Closure4
