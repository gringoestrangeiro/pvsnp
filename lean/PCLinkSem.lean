import PCLinkRun
import PCTight

/-!
# Program link: lines as polynomials, and the rules' closure

The program's lines are read as polynomials over GF(3): a line (form, r) is form − r. This file
proves that the set of polynomials that are combinations of the pivots is closed under the four
`PCTight.Derives` moves, as long as the program has multiplied every low-degree pivot by every
variable. That is what the loop guarantees when it ends without finding 0 = r.

* `lval`: a line's value at a point σ of GF(3)^n. `span_val`: a line in the span of the pivots
  has, at every point, the value of its combination.
* `coef_indep`: independence over GF(3): a combination of distinct reduced monomials that is 0
  at every point has every coefficient 0 (from `PCLinkPoly.indep`).
* `expr_nf`: every expression of degree ≤ d in variables below n is, at every point, a
  combination of columns of degree at most its own degree (plus a constant).
* `SpanRep`: an expression is, as a function, a combination of the pivots.
  `spanRep_lin`, `spanRep_congr`: closed under `lin` and `congr`. `spanRep_mul`: closed under
  `mulv` for expressions of degree below d: the expression's combination only uses pivots of
  degree below d (normal form + independence + graded echelon), and those were multiplied.
* `spanRep_one_false`: 1 is never such a combination (independence + echelon).
* `edge_lval`, `mul_lval`: the edge equation's line is E a b; y_v times a line is y_v·(line).
-/

namespace PCLink

open PCCert PCCertSize
open Integrator (Graph Mono monoMul monoDeg)
open PCTight (Expr)

/-! ## Sums in GF(3) -/

/-- Σ_{k < m} f k in GF(3). -/
def fsum (f : Nat → Fin 3) : Nat → Fin 3
  | 0 => 0
  | m + 1 => fsum f m + f m

theorem fsum_add (f g : Nat → Fin 3) (m : Nat) :
    fsum (fun k => f k + g k) m = fsum f m + fsum g m := by
  induction m with
  | zero => simp [fsum]
  | succ m ih => simp only [fsum, ih]; grind

theorem fsum_mul (c : Fin 3) (f : Nat → Fin 3) (m : Nat) :
    fsum (fun k => c * f k) m = c * fsum f m := by
  induction m with
  | zero => simp [fsum]
  | succ m ih => simp only [fsum, ih]; grind

theorem fsum_mul_right (f : Nat → Fin 3) (c : Fin 3) (m : Nat) :
    fsum (fun k => f k * c) m = fsum f m * c := by
  induction m with
  | zero => simp [fsum]
  | succ m ih => simp only [fsum, ih]; grind

theorem fsum_congr {f g : Nat → Fin 3} {m : Nat} (h : ∀ k, k < m → f k = g k) :
    fsum f m = fsum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem fsum_zero {f : Nat → Fin 3} {m : Nat} (h : ∀ k, k < m → f k = 0) : fsum f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]
    decide

theorem fsum_single {f : Nat → Fin 3} {m j : Nat} (hj : j < m)
    (h : ∀ k, k < m → k ≠ j → f k = 0) : fsum f m = f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [fsum]
    by_cases hjm : j = m
    · subst hjm
      rw [fsum_zero (fun k hk => h k (by omega) (by omega))]
      grind
    · rw [ih (by omega) (fun k hk hkj => h k (by omega) hkj), h m (by omega) (Ne.symm hjm)]
      grind

theorem fsum_swap (g : Nat → Nat → Fin 3) (M N : Nat) :
    fsum (fun t => fsum (fun k => g k t) M) N = fsum (fun k => fsum (fun t => g k t) N) M := by
  induction N with
  | zero =>
    simp only [fsum]
    exact (fsum_zero (fun _ _ => rfl)).symm
  | succ N ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

/-! ## The value of a line -/

/-- The program's values for a point σ of GF(3)^n. -/
def yOf (σ : Nat → Fin 3) : Nat → Nat := fun v => (σ v).val

theorem yOf_lt (σ : Nat → Fin 3) (v : Nat) : yOf σ v < 3 := (σ v).isLt

/-- A monomial's value at σ. -/
def mvalF (σ : Nat → Fin 3) (m : Mono) : Fin 3 := f3 (monoVal (yOf σ) m)

/-- Column t's value at σ. -/
def colF (cols : Array Mono) (σ : Nat → Fin 3) (t : Nat) : Fin 3 := mvalF σ ((cols[t]?).getD [])

/-- A line's value at σ, read as the polynomial form − r. -/
def lval (cols : Array Mono) (σ : Nat → Fin 3) (L : Line) : Fin 3 :=
  fsum (fun t => cv (L.p, L.q) t * colF cols σ t) cols.size + 2 * f3 L.r

/-- Pivot k's value at σ (0 without a pivot). -/
def pw (cols : Array Mono) (σ : Nat → Fin 3) (piv : Piv) (k : Nat) : Fin 3 :=
  match piv k with
  | some P => lval cols σ P
  | none => 0

/-- The value of the combination Σ aₖ·Pₖ of the pivots at σ. -/
def cval (cols : Array Mono) (σ : Nat → Fin 3) (piv : Piv) (a : Nat → Fin 3) : Fin 3 :=
  fsum (fun k => a k * pw cols σ piv k) cols.size

theorem f3_val (x : Fin 3) : f3 x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem f3_eq_of_mod {x y : Nat} (h : x % 3 = y % 3) : f3 x = f3 y := Fin.ext h

theorem f3_semW (w : Nat → Nat) (p q : Nat) (m : Nat) :
    f3 (semW w p q m) = fsum (fun t => cv (p, q) t * f3 (w t)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [semW, fsum, f3_add, f3_mul, ih]
    show f3 (Cert.coef3 p q m) * f3 (w m) + _ = _ + f3 (Cert.coef3 p q m) * f3 (w m)
    grind

/-- The line's value, through the program's `formSem`. -/
theorem lval_eq (cols : Array Mono) (σ : Nat → Fin 3) (L : Line) :
    lval cols σ L = f3 (formSem (yOf σ) cols (L.p, L.q) + 2 * L.r) := by
  rw [f3_add, f3_mul]
  unfold formSem
  rw [f3_semW]
  rfl

theorem psum_fsum (piv : Piv) (a : Nat → Fin 3) (t m : Nat) :
    psum piv a t m = fsum (fun k => pterm piv a t k) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [psum, fsum, ih]

theorem rsum_fsum (piv : Piv) (a : Nat → Fin 3) (m : Nat) :
    rsum piv a m = fsum (fun k => rterm piv a k) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rsum, fsum, ih]

/-- A combination's value, column by column: Σₜ (Σₖ aₖ·Pₖ[t])·(column t) − Σₖ aₖ·rₖ. -/
theorem cval_eq (cols : Array Mono) (σ : Nat → Fin 3) (piv : Piv) (a : Nat → Fin 3) :
    cval cols σ piv a = fsum (fun t => psum piv a t cols.size * colF cols σ t) cols.size +
      2 * rsum piv a cols.size := by
  have h2 : fsum (fun t => psum piv a t cols.size * colF cols σ t) cols.size =
      fsum (fun k => fsum (fun t => pterm piv a t k * colF cols σ t) cols.size) cols.size := by
    refine Eq.trans ?_ (fsum_swap (fun k t => pterm piv a t k * colF cols σ t) cols.size cols.size)
    apply fsum_congr
    intro t _
    rw [psum_fsum, ← fsum_mul_right]
  rw [h2, rsum_fsum, ← fsum_mul, ← fsum_add]
  unfold cval
  apply fsum_congr
  intro k _
  unfold pw pterm rterm
  cases piv k with
  | none =>
    simp only
    have h0 : fsum (fun t => (0 : Fin 3) * colF cols σ t) cols.size = 0 :=
      fsum_zero (fun t _ => by grind)
    rw [h0]
    grind
  | some P =>
    simp only
    have h3 : fsum (fun t => a k * cv (P.p, P.q) t * colF cols σ t) cols.size =
        a k * fsum (fun t => cv (P.p, P.q) t * colF cols σ t) cols.size := by
      rw [← fsum_mul]
      apply fsum_congr
      intro t _
      grind
    rw [h3]
    unfold lval
    grind

/-- **A line in the span has, at every point, the value of its combination.** -/
theorem span_val {cols : Array Mono} {piv : Piv} {L : Line} {a : Nat → Fin 3}
    (ha : ∀ t < cols.size, cv (L.p, L.q) t = psum piv a t cols.size)
    (hr : f3 L.r = rsum piv a cols.size) (σ : Nat → Fin 3) :
    lval cols σ L = cval cols σ piv a := by
  rw [cval_eq]
  unfold lval
  have h1 : fsum (fun t => cv (L.p, L.q) t * colF cols σ t) cols.size =
      fsum (fun t => psum piv a t cols.size * colF cols σ t) cols.size :=
    fsum_congr (fun t ht => by rw [ha t ht])
  rw [h1, hr]

theorem cval_zero (cols : Array Mono) (σ : Nat → Fin 3) (piv : Piv) :
    cval cols σ piv (fun _ => 0) = 0 :=
  fsum_zero (fun k _ => by grind)

theorem cval_lin (cols : Array Mono) (σ : Nat → Fin 3) (piv : Piv) (a b : Fin 3)
    (α β : Nat → Fin 3) :
    cval cols σ piv (fun k => a * α k + b * β k) =
      a * cval cols σ piv α + b * cval cols σ piv β := by
  unfold cval
  rw [← fsum_mul, ← fsum_mul, ← fsum_add]
  apply fsum_congr
  intro k _
  grind

/-! ## Independence over GF(3) -/

/-- The terms Σ_{k<m} c_k · cols[k] as a list for `indep`. -/
def coefTerms (cols : Array Mono) (c : Nat → Fin 3) : Nat → List (Nat × Mono)
  | 0 => []
  | k + 1 => ((c k).val, (cols[k]?).getD []) :: coefTerms cols c k

theorem coefTerms_monos (cols : Array Mono) (c : Nat → Fin 3) (k : Nat) :
    (coefTerms cols c k).map (·.2) = (formTerms cols (0, 0) k).map (·.2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [coefTerms, formTerms, List.map_cons, ih]

theorem mem_coefTerms {cols : Array Mono} {c : Nat → Fin 3} {k : Nat} {t : Nat × Mono}
    (ht : t ∈ coefTerms cols c k) : ∃ j, j < k ∧ t = ((c j).val, (cols[j]?).getD []) := by
  induction k with
  | zero => cases ht
  | succ k ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨k, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih ht
      exact ⟨j, by omega, rfl⟩

theorem coefTerms_mem (cols : Array Mono) (c : Nat → Fin 3) {j k : Nat} (hj : j < k) :
    ((c j).val, (cols[j]?).getD []) ∈ coefTerms cols c k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem polyVal_coefTerms (y : Nat → Nat) (cols : Array Mono) (c : Nat → Fin 3) (k : Nat) :
    f3 (polyVal y (coefTerms cols c k)) = fsum (fun t => c t * f3 (colVal y cols t)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [coefTerms, polyVal, f3_add, f3_mul, ih, fsum, f3_val]
    show c k * f3 (colVal y cols k) + _ = _
    grind

/-- **Independence over GF(3).** If Σ c_t·(column t) + c₀ is 0 at every point, every c_t and
c₀ are 0. -/
theorem coef_indep {n : Nat} {cols : Array Mono} (hc : GoodCols n cols) (c : Nat → Fin 3)
    (c0 : Fin 3)
    (h : ∀ σ : Nat → Fin 3, fsum (fun t => c t * colF cols σ t) cols.size + c0 = 0) :
    (∀ t < cols.size, c t = 0) ∧ c0 = 0 := by
  have hmono : ∀ t ∈ coefTerms cols c cols.size, t.2 ≠ [] ∧ ValidMono t.2 ∧ VarsIn 0 n t.2 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_coefTerms ht
    simp only
    rw [getD_col hj]
    exact ⟨hc.nonempty j hj, hc.valid j hj⟩
  have hall := indep n 0 n (by omega) ((c0.val, []) :: coefTerms cols c cols.size)
    (by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp [VarsIn]⟩
      · exact (hmono t ht).2)
    (by
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        obtain ⟨t, ht, heq⟩ := List.mem_map.1 hmem
        exact (hmono t ht).1 heq
      · rw [coefTerms_monos]
        exact formTerms_nodup hc (0, 0) _ (Nat.le_refl _))
    (by
      intro y hy
      have hσ : yOf (fun v => f3 (y v)) = y := by
        funext v
        simp only [yOf, f3]
        exact Nat.mod_eq_of_lt (hy v)
      have h1 := h (fun v => f3 (y v))
      simp only [colF, mvalF, hσ] at h1
      apply f3_eq_zero.1
      simp only [polyVal, monoVal, f3_add, f3_mul, polyVal_coefTerms, f3_val]
      simp only [colVal]
      have e1 : f3 1 = 1 := rfl
      rw [e1]
      grind)
  refine ⟨fun t ht => ?_, ?_⟩
  · have := hall _ (List.mem_cons_of_mem _ (coefTerms_mem cols c ht))
    simp only at this
    apply Fin.ext
    have := (c t).isLt
    simp only [Fin.val_zero]
    omega
  · have := hall (c0.val, []) (List.mem_cons_self ..)
    simp only at this
    apply Fin.ext
    have := c0.isLt
    simp only [Fin.val_zero]
    omega

/-! ## Products of monomials -/

theorem foldl_deg (m : Mono) : ∀ acc, m.foldl (fun s p => s + p.2) acc = acc + monoDeg m := by
  induction m with
  | nil => intro acc; simp [monoDeg]
  | cons x m ih =>
    intro acc
    simp only [List.foldl_cons, monoDeg]
    rw [ih, ih]
    omega

theorem monoDeg_nil : monoDeg [] = 0 := rfl

theorem monoDeg_cons (x : Nat × Nat) (m : Mono) : monoDeg (x :: m) = x.2 + monoDeg m := by
  show List.foldl _ (0 + x.2) m = _
  rw [foldl_deg]
  omega

theorem mem_monoMul : ∀ (s t : Mono) (p : Nat × Nat), p ∈ monoMul s t →
    (∃ q ∈ s, q.1 = p.1) ∨ (∃ q ∈ t, q.1 = p.1) := by
  intro s t
  induction s, t using Integrator.monoMul.induct with
  | case1 t =>
    intro p hp
    simp only [monoMul] at hp
    exact Or.inr ⟨p, hp, rfl⟩
  | case2 s hs =>
    intro p hp
    cases s with
    | nil => exact absurd rfl hs
    | cons x xs =>
      simp only [monoMul] at hp
      exact Or.inl ⟨p, hp, rfl⟩
  | case3 v a s w b t hvw ih =>
    intro p hp
    simp only [monoMul, if_pos hvw] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl ⟨_, List.mem_cons_self .., rfl⟩
    · rcases ih p hp with ⟨q, hq, e⟩ | h
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, e⟩
      · exact Or.inr h
  | case4 v a s w b t hvw hwv ih =>
    intro p hp
    simp only [monoMul, if_neg hvw, if_pos hwv] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr ⟨_, List.mem_cons_self .., rfl⟩
    · rcases ih p hp with h | ⟨q, hq, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩
  | case5 v a s w b t hvw hwv ih =>
    intro p hp
    simp only [monoMul, if_neg hvw, if_neg hwv] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl ⟨_, List.mem_cons_self .., rfl⟩
    · rcases ih p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, e⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem monoMul_vars {B N : Nat} {s t : Mono} (hs : VarsIn B N s) (ht : VarsIn B N t) :
    VarsIn B N (monoMul s t) := by
  intro p hp
  rcases mem_monoMul s t p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
  · rw [← e]; exact hs q hq
  · rw [← e]; exact ht q hq

/-- Every variable of the product is above B when every variable of both factors is. -/
theorem monoMul_above {B : Nat} {s t : Mono} (hs : ∀ q ∈ s, B < q.1) (ht : ∀ q ∈ t, B < q.1) :
    ∀ p ∈ monoMul s t, B < p.1 := by
  intro p hp
  rcases mem_monoMul s t p hp with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
  · rw [← e]; exact hs q hq
  · rw [← e]; exact ht q hq

theorem valid_tail {x : Nat × Nat} {s : Mono} (h : ValidMono (x :: s)) : ValidMono s :=
  ⟨(List.pairwise_cons.1 h.1).2, fun p hp => h.2 p (List.mem_cons_of_mem _ hp)⟩

theorem valid_above {x : Nat × Nat} {s : Mono} (h : ValidMono (x :: s)) : ∀ q ∈ s, x.1 < q.1 :=
  (List.pairwise_cons.1 h.1).1

theorem monoMul_valid : ∀ (s t : Mono), ValidMono s → ValidMono t → ValidMono (monoMul s t) := by
  intro s t
  induction s, t using Integrator.monoMul.induct with
  | case1 t =>
    intro _ ht
    simpa [monoMul] using ht
  | case2 s hs =>
    intro hs' _
    cases s with
    | nil => exact absurd rfl hs
    | cons x xs => simpa [monoMul] using hs'
  | case3 v a s w b t hvw ih =>
    intro hs ht
    simp only [monoMul, if_pos hvw]
    have hrec := ih (valid_tail hs) ht
    have hsa : ∀ q ∈ s, v < q.1 := valid_above hs
    have hta : ∀ q ∈ t, w < q.1 := valid_above ht
    refine ⟨List.pairwise_cons.2 ⟨fun p hp => ?_, hrec.1⟩, fun p hp => ?_⟩
    · refine monoMul_above (B := v) (s := s) (t := (w, b) :: t) hsa (fun q hq => ?_) p hp
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hvw
      · have := hta q hq
        omega
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hs.2 _ (List.mem_cons_self ..)
      · exact hrec.2 p hp
  | case4 v a s w b t hvw hwv ih =>
    intro hs ht
    simp only [monoMul, if_neg hvw, if_pos hwv]
    have hrec := ih hs (valid_tail ht)
    have hta : ∀ q ∈ t, w < q.1 := valid_above ht
    have hsa : ∀ q ∈ s, v < q.1 := valid_above hs
    refine ⟨List.pairwise_cons.2 ⟨fun p hp => ?_, hrec.1⟩, fun p hp => ?_⟩
    · refine monoMul_above (B := w) (s := (v, a) :: s) (t := t) (fun q hq => ?_) hta p hp
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hwv
      · have := hsa q hq
        omega
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ht.2 _ (List.mem_cons_self ..)
      · exact hrec.2 p hp
  | case5 v a s w b t hvw hwv ih =>
    intro hs ht
    have hw : w = v := by omega
    subst hw
    simp only [monoMul, if_neg hvw]
    have hrec := ih (valid_tail hs) (valid_tail ht)
    have hsa : ∀ q ∈ s, w < q.1 := valid_above hs
    have hta : ∀ q ∈ t, w < q.1 := valid_above ht
    refine ⟨List.pairwise_cons.2 ⟨fun p hp => ?_, hrec.1⟩, fun p hp => ?_⟩
    · exact monoMul_above (s := s) (t := t) hsa hta p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · have ha := hs.2 _ (List.mem_cons_self ..)
        have hb := ht.2 _ (List.mem_cons_self ..)
        simp only at ha hb ⊢
        split <;> omega
      · exact hrec.2 p hp

theorem monoMul_deg : ∀ (s t : Mono), monoDeg (monoMul s t) ≤ monoDeg s + monoDeg t := by
  intro s t
  induction s, t using Integrator.monoMul.induct with
  | case1 t => simp [monoMul, monoDeg_nil]
  | case2 s hs =>
    cases s with
    | nil => exact absurd rfl hs
    | cons x xs => simp [monoMul, monoDeg_nil]
  | case3 v a s w b t hvw ih =>
    simp only [monoMul, if_pos hvw, monoDeg_cons] at ih ⊢
    omega
  | case4 v a s w b t hvw hwv ih =>
    simp only [monoMul, if_neg hvw, if_pos hwv, monoDeg_cons] at ih ⊢
    omega
  | case5 v a s w b t hvw hwv ih =>
    simp only [monoMul, if_neg hvw, if_neg hwv, monoDeg_cons]
    have : (if a + b ≥ 3 then (a + b - 1) % 2 + 1 else a + b) ≤ a + b := by split <;> omega
    omega

theorem monoMul_ne_nil {s t : Mono} (hs : s ≠ []) : monoMul s t ≠ [] := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x xs =>
    cases t with
    | nil => simp [monoMul]
    | cons y ys =>
      obtain ⟨v, a⟩ := x
      obtain ⟨w, b⟩ := y
      simp only [monoMul]
      split
      · simp
      · split <;> simp

theorem mvalF_mul (σ : Nat → Fin 3) (s t : Mono) :
    mvalF σ (monoMul s t) = mvalF σ s * mvalF σ t := by
  unfold mvalF
  rw [← f3_mul]
  exact Fin.ext (monoVal_mul (yOf σ) (yOf_lt σ) s t)

theorem mvalF_nil (σ : Nat → Fin 3) : mvalF σ [] = 1 := rfl

theorem mvalF_one (σ : Nat → Fin 3) (v : Nat) : mvalF σ [(v, 1)] = σ v := by
  simp only [mvalF, monoVal, yOf]
  generalize σ v = x
  revert x
  decide

theorem mvalF_sq (σ : Nat → Fin 3) (u : Nat) : mvalF σ [(u, 2)] = σ u * σ u := by
  simp only [mvalF, monoVal, yOf]
  generalize σ u = x
  revert x
  decide

theorem mvalF_pair (σ : Nat → Fin 3) (u v : Nat) : mvalF σ [(u, 1), (v, 1)] = σ u * σ v := by
  simp only [mvalF, monoVal, yOf]
  generalize σ u = x
  generalize σ v = z
  revert x z
  decide

/-! ## Normal forms of expressions -/

/-- Every variable of p is below n. -/
def VarsLt (n : Nat) : Expr → Prop
  | .const _ => True
  | .var v => v < n
  | .add p q => VarsLt n p ∧ VarsLt n q
  | .mul p q => VarsLt n p ∧ VarsLt n q

theorem varsLt_rename {n : Nat} {ρ : Nat → Nat} (hρ : ∀ v, ρ v < n) :
    ∀ p : Expr, VarsLt n (p.rename ρ)
  | .const _ => trivial
  | .var v => hρ v
  | .add p q => ⟨varsLt_rename hρ p, varsLt_rename hρ q⟩
  | .mul p q => ⟨varsLt_rename hρ p, varsLt_rename hρ q⟩

/-- Σ a·m(σ) over a list of terms. -/
def tval (σ : Nat → Fin 3) : List (Fin 3 × Mono) → Fin 3
  | [] => 0
  | x :: ts => x.1 * mvalF σ x.2 + tval σ ts

theorem tval_append (σ : Nat → Fin 3) (P Q : List (Fin 3 × Mono)) :
    tval σ (P ++ Q) = tval σ P + tval σ Q := by
  induction P with
  | nil => simp only [List.nil_append, tval]; grind
  | cons x P ih => simp only [List.cons_append, tval, ih]; grind

/-- The product of two term lists. -/
def tmul (P Q : List (Fin 3 × Mono)) : List (Fin 3 × Mono) :=
  P.flatMap (fun x => Q.map (fun y => (x.1 * y.1, monoMul x.2 y.2)))

theorem tval_map (σ : Nat → Fin 3) (x : Fin 3 × Mono) (Q : List (Fin 3 × Mono)) :
    tval σ (Q.map (fun y => (x.1 * y.1, monoMul x.2 y.2))) = x.1 * mvalF σ x.2 * tval σ Q := by
  induction Q with
  | nil => simp only [List.map_nil, tval]; grind
  | cons y Q ih => simp only [List.map_cons, tval, ih, mvalF_mul]; grind

theorem tval_tmul (σ : Nat → Fin 3) (P Q : List (Fin 3 × Mono)) :
    tval σ (tmul P Q) = tval σ P * tval σ Q := by
  induction P with
  | nil => simp only [tmul, List.flatMap_nil, tval]; grind
  | cons x P ih =>
    simp only [tmul, List.flatMap_cons] at ih ⊢
    rw [tval_append, tval_map, ih, tval]
    grind

/-- Every expression in variables below n is, at every point, a list of terms with reduced
monomials of degree at most its own degree. -/
theorem nf_exists (n : Nat) : ∀ (p : Expr), VarsLt n p →
    ∃ P : List (Fin 3 × Mono),
      (∀ x ∈ P, ValidMono x.2 ∧ VarsIn 0 n x.2 ∧ monoDeg x.2 ≤ p.deg) ∧
      ∀ σ, p.eval σ = tval σ P
  | .const c, _ => by
    refine ⟨[(c, [])], fun x hx => ?_, fun σ => ?_⟩
    · rcases List.mem_singleton.1 hx with rfl
      exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp [VarsIn], by simp [monoDeg_nil]⟩
    · simp only [Expr.eval, tval, mvalF_nil]
      grind
  | .var v, hv => by
    refine ⟨[(1, [(v, 1)])], fun x hx => ?_, fun σ => ?_⟩
    · rcases List.mem_singleton.1 hx with rfl
      refine ⟨⟨List.pairwise_singleton _ _, by simp⟩, ?_, Nat.le_of_eq rfl⟩
      intro p hp
      rcases List.mem_singleton.1 hp with rfl
      exact ⟨Nat.zero_le _, hv⟩
    · simp only [Expr.eval, tval, mvalF_one]
      grind
  | .add p q, hpq => by
    obtain ⟨P, hP, eP⟩ := nf_exists n p hpq.1
    obtain ⟨Q, hQ, eQ⟩ := nf_exists n q hpq.2
    refine ⟨P ++ Q, fun x hx => ?_, fun σ => ?_⟩
    · simp only [Expr.deg]
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨h1, h2, h3⟩ := hP x hx
        exact ⟨h1, h2, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hQ x hx
        exact ⟨h1, h2, by omega⟩
    · simp only [Expr.eval, eP σ, eQ σ, tval_append]
  | .mul p q, hpq => by
    obtain ⟨P, hP, eP⟩ := nf_exists n p hpq.1
    obtain ⟨Q, hQ, eQ⟩ := nf_exists n q hpq.2
    refine ⟨tmul P Q, fun x hx => ?_, fun σ => ?_⟩
    · simp only [tmul, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := hx
      obtain ⟨a1, b1, c1⟩ := hP x1 hx1
      obtain ⟨a2, b2, c2⟩ := hQ x2 hx2
      refine ⟨monoMul_valid _ _ a1 a2, monoMul_vars b1 b2, ?_⟩
      have := monoMul_deg x1.2 x2.2
      simp only [Expr.deg]
      omega
    · simp only [Expr.eval, eP σ, eQ σ, tval_tmul]

/-- **Normal form over the columns.** Terms whose monomials are columns (or 1) are, at every
point, Σ c_t·(column t) + c₀, with c_t = 0 unless some term's monomial is column t. -/
theorem regroup {n d : Nat} {cols : Array Mono}
    (hcomp : ∀ m, ValidMono m → m ≠ [] → VarsIn 0 n m → monoDeg m ≤ d →
      ∃ t, ∃ h : t < cols.size, cols[t] = m) :
    ∀ (P : List (Fin 3 × Mono)), (∀ x ∈ P, ValidMono x.2 ∧ VarsIn 0 n x.2 ∧ monoDeg x.2 ≤ d) →
      ∃ (c : Nat → Fin 3) (c0 : Fin 3),
        (∀ t (h : t < cols.size), (∀ x ∈ P, x.2 ≠ cols[t]) → c t = 0) ∧
        ∀ σ, tval σ P = fsum (fun t => c t * colF cols σ t) cols.size + c0
  | [], _ => ⟨fun _ => 0, 0, fun _ _ _ => rfl, fun σ => by
      simp only [tval]
      rw [fsum_zero (fun t _ => by grind)]
      grind⟩
  | x :: P, hP => by
    obtain ⟨c, c0, hsupp, hval⟩ := regroup hcomp P (fun y hy => hP y (List.mem_cons_of_mem _ hy))
    obtain ⟨hv, hvars, hdeg⟩ := hP x (List.mem_cons_self ..)
    by_cases hx : x.2 = []
    · refine ⟨c, x.1 + c0,
        fun t h hne => hsupp t h (fun y hy => hne y (List.mem_cons_of_mem _ hy)), fun σ => ?_⟩
      simp only [tval, hval, hx, mvalF_nil]
      grind
    · obtain ⟨t0, ht0, hcol⟩ := hcomp x.2 hv hx hvars hdeg
      refine ⟨fun t => if t = t0 then x.1 + c t else c t, c0, fun t h hne => ?_, fun σ => ?_⟩
      · have htne : t ≠ t0 := by
          intro e
          subst e
          exact hne x (List.mem_cons_self ..) hcol.symm
        simp only [if_neg htne]
        exact hsupp t h (fun y hy => hne y (List.mem_cons_of_mem _ hy))
      · simp only [tval, hval]
        have hsplit : fsum (fun t => (if t = t0 then x.1 + c t else c t) * colF cols σ t)
              cols.size =
            fsum (fun t => c t * colF cols σ t) cols.size + x.1 * colF cols σ t0 := by
          have e1 : (fun t => (if t = t0 then x.1 + c t else c t) * colF cols σ t) =
              (fun t => c t * colF cols σ t + (if t = t0 then x.1 * colF cols σ t else 0)) := by
            funext t
            split <;> grind
          rw [e1, fsum_add]
          have e2 : fsum (fun t => if t = t0 then x.1 * colF cols σ t else 0) cols.size =
              x.1 * colF cols σ t0 := by
            rw [fsum_single ht0 (fun k _ hk => by simp [hk])]
            simp
          rw [e2]
        rw [hsplit]
        have e3 : colF cols σ t0 = mvalF σ x.2 := by
          simp only [colF, getD_col ht0, hcol]
        rw [e3]
        grind

/-- **Normal form of an expression**: of degree ≤ d, in variables below n, it is at every point
Σ c_t·(column t) + c₀, with c_t = 0 on every column of degree above its own. -/
theorem expr_nf {n d : Nat} {cols : Array Mono}
    (hcomp : ∀ m, ValidMono m → m ≠ [] → VarsIn 0 n m → monoDeg m ≤ d →
      ∃ t, ∃ h : t < cols.size, cols[t] = m)
    (p : Expr) (hp : VarsLt n p) (hd : p.deg ≤ d) :
    ∃ (c : Nat → Fin 3) (c0 : Fin 3),
      (∀ t (h : t < cols.size), p.deg < monoDeg cols[t] → c t = 0) ∧
      ∀ σ, p.eval σ = fsum (fun t => c t * colF cols σ t) cols.size + c0 := by
  obtain ⟨P, hP, hval⟩ := nf_exists n p hp
  obtain ⟨c, c0, hsupp, hval2⟩ := regroup hcomp P
    (fun x hx => ⟨(hP x hx).1, (hP x hx).2.1, Nat.le_trans (hP x hx).2.2 hd⟩)
  refine ⟨c, c0, fun t h hlt => hsupp t h (fun x hx he => ?_), fun σ => (hval σ).trans (hval2 σ)⟩
  have := (hP x hx).2.2
  rw [he] at this
  omega

/-! ## Combinations of the pivots -/

/-- p is, as a function on GF(3)^n, a combination of the pivots. -/
def SpanRep (cols : Array Mono) (piv : Piv) (p : Expr) : Prop :=
  ∃ a : Nat → Fin 3, ∀ σ, p.eval σ = cval cols σ piv a

theorem spanRep_line {cols : Array Mono} {piv : Piv} {L : Line} {p : Expr}
    (hL : InSpan cols.size piv L) (hp : ∀ σ, p.eval σ = lval cols σ L) : SpanRep cols piv p := by
  obtain ⟨a, ha, hr⟩ := hL
  exact ⟨a, fun σ => (hp σ).trans (span_val ha hr σ)⟩

theorem spanRep_lin {cols : Array Mono} {piv : Piv} {p q : Expr} (a b : Fin 3)
    (hp : SpanRep cols piv p) (hq : SpanRep cols piv q) :
    SpanRep cols piv (.add (.mul (.const a) p) (.mul (.const b) q)) := by
  obtain ⟨α, hα⟩ := hp
  obtain ⟨β, hβ⟩ := hq
  refine ⟨fun k => a * α k + b * β k, fun σ => ?_⟩
  rw [cval_lin]
  simp only [Expr.eval, hα σ, hβ σ]

theorem spanRep_congr {cols : Array Mono} {piv : Piv} {p q : Expr} (hp : SpanRep cols piv p)
    (h : ∀ σ, p.eval σ = q.eval σ) : SpanRep cols piv q := by
  obtain ⟨α, hα⟩ := hp
  exact ⟨α, fun σ => (h σ).symm.trans (hα σ)⟩

/-- Graded echelon, for an upward-closed set U of columns: a combination of leading pivots that
is 0 at every column of U has coefficient 0 on every pivot of U. -/
theorem graded_up {C : Nat} {piv : Piv} (hl : Leads piv) (a : Nat → Fin 3) (U : Nat → Prop)
    (hU : ∀ s t, U s → s ≤ t → t < C → U t)
    (hz : ∀ t, U t → t < C → psum piv a t C = 0) :
    ∀ k, U k → k < C → (piv k).isSome → a k = 0 := by
  have step : ∀ j, ∀ k, U k → k < C → C ≤ k + j → (piv k).isSome → a k = 0 := by
    intro j
    induction j with
    | zero => intro k _ hk hC _; omega
    | succ j ih =>
      intro k hUk hk hC hs
      have habove : ∀ k', k < k' → k' < C → pterm piv a k k' = 0 := by
        intro k' hkk' hk'C
        unfold pterm
        cases hp : piv k' with
        | none => rfl
        | some P =>
          rw [ih k' (hU k k' hUk (by omega) hk'C) hk'C (by omega) (by simp [hp])]
          simp
      have hbelow : ∀ k', k' < k → pterm piv a k k' = 0 := by
        intro k' hk'
        unfold pterm
        cases hp : piv k' with
        | none => rfl
        | some P =>
          dsimp only
          rw [(hl k' P hp).2 k hk']
          simp
      have h1 := psum_tail piv a k (k + 1) C (by omega) (fun k' h1 h2 => habove k' (by omega) h2)
      have h2 : psum piv a k k = 0 := by
        have := psum_tail piv a k 0 k (by omega) (fun k' _ h2 => hbelow k' h2)
        rw [this]
        rfl
      have hcol := hz k hUk hk
      rw [h1] at hcol
      simp only [psum, h2] at hcol
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hs
      unfold pterm at hcol
      rw [hP] at hcol
      exact mul_eq_zero_f3 (hl k P hP).1 (by simpa using hcol)
  intro k hUk hk hs
  exact step C k hUk hk (by omega) hs

/-- **`mulv`.** If p (degree below d, variables below n) is a combination of the pivots, and
y_v times every pivot of degree below d is one too, then y_v·p is one. -/
theorem spanRep_mul {n d : Nat} {cols : Array Mono} {piv : Piv} (hc : GoodCols n cols)
    (hcomp : ∀ m, ValidMono m → m ≠ [] → VarsIn 0 n m → monoDeg m ≤ d →
      ∃ t, ∃ h : t < cols.size, cols[t] = m)
    (hsort : ∀ s t (hst : s ≤ t) (ht : t < cols.size),
      monoDeg (cols[s]'(Nat.lt_of_le_of_lt hst ht)) ≤ monoDeg cols[t])
    (hlead : Leads piv) {v : Nat}
    (hmul : ∀ k P, piv k = some P → ∀ (hk : k < cols.size), monoDeg cols[k] < d →
      ∃ β : Nat → Fin 3, ∀ σ, σ v * lval cols σ P = cval cols σ piv β)
    {p : Expr} (hp : VarsLt n p) (hdeg : p.deg < d) (hrep : SpanRep cols piv p) :
    SpanRep cols piv (.mul (.var v) p) := by
  obtain ⟨α, hα⟩ := hrep
  -- the normal form of p has no column of degree ≥ d
  obtain ⟨c, c0, hsupp, hnf⟩ := expr_nf hcomp p hp (Nat.le_of_lt hdeg)
  -- the combination's coefficients are the normal form's (independence)
  have hcoef : ∀ t, t < cols.size → psum piv α t cols.size = c t := by
    have key := coef_indep hc (fun t => psum piv α t cols.size + 2 * c t)
      (2 * rsum piv α cols.size + 2 * c0)
      (fun σ => by
        have e1 := hα σ
        rw [cval_eq] at e1
        have e2 := hnf σ
        have e3 : fsum (fun t => (psum piv α t cols.size + 2 * c t) * colF cols σ t) cols.size =
            fsum (fun t => psum piv α t cols.size * colF cols σ t) cols.size +
            2 * fsum (fun t => c t * colF cols σ t) cols.size := by
          rw [← fsum_mul, ← fsum_add]
          apply fsum_congr
          intro t _
          grind
        rw [e3]
        grind)
    intro t ht
    have h1 : psum piv α t cols.size + 2 * c t = 0 := key.1 t ht
    generalize psum piv α t cols.size = x at h1 ⊢
    generalize c t = z at h1 ⊢
    revert x z
    decide
  -- so every pivot of degree ≥ d has coefficient 0 (graded echelon)
  have hzero := graded_up hlead α (fun t => ∃ h : t < cols.size, d ≤ monoDeg cols[t])
    (fun s t ⟨hs, hds⟩ hst ht => ⟨ht, Nat.le_trans hds (hsort s t hst ht)⟩)
    (fun t ⟨h, hdt⟩ _ => by rw [hcoef t h]; exact hsupp t h (by omega))
  -- y_v times each low pivot, as a combination (0 where there is no pivot)
  have hβ : ∀ k, ∃ β : Nat → Fin 3,
      (∀ P, piv k = some P → ∀ (hk : k < cols.size), monoDeg cols[k] < d →
        ∀ σ, σ v * lval cols σ P = cval cols σ piv β) ∧ (piv k = none → β = fun _ => 0) := by
    intro k
    cases hk : piv k with
    | none => exact ⟨fun _ => 0, (fun P h => by cases h), fun _ => rfl⟩
    | some P =>
      by_cases hkC : k < cols.size
      · by_cases hdk : monoDeg cols[k] < d
        · obtain ⟨β, hb⟩ := hmul k P hk hkC hdk
          refine ⟨β, fun P' hP' _ _ => ?_, fun h => by cases h⟩
          cases hP'
          exact hb
        · exact ⟨fun _ => 0, fun P' _ hk' hd' => absurd hd' hdk, fun h => by cases h⟩
      · exact ⟨fun _ => 0, fun P' _ hk' => absurd hk' hkC, fun h => by cases h⟩
  let B : Nat → Nat → Fin 3 := fun k => Classical.choose (hβ k)
  have hB : ∀ k, (∀ P, piv k = some P → ∀ (hk : k < cols.size), monoDeg cols[k] < d →
        ∀ σ, σ v * lval cols σ P = cval cols σ piv (B k)) ∧ (piv k = none → B k = fun _ => 0) :=
    fun k => Classical.choose_spec (hβ k)
  refine ⟨fun j => fsum (fun k => α k * B k j) cols.size, fun σ => ?_⟩
  -- σ v · Σₖ αₖ·Pₖ = Σₖ αₖ·(σ v · Pₖ) = Σₖ αₖ·Σⱼ Bₖⱼ·Pⱼ = Σⱼ (Σₖ αₖ·Bₖⱼ)·Pⱼ
  have step1 : σ v * cval cols σ piv α =
      fsum (fun k => α k * cval cols σ piv (B k)) cols.size := by
    unfold cval
    rw [← fsum_mul]
    apply fsum_congr
    intro k hk
    cases hpk : piv k with
    | none =>
      rw [(hB k).2 hpk]
      have : pw cols σ piv k = 0 := by simp [pw, hpk]
      rw [this]
      have h0 := cval_zero cols σ piv
      unfold cval at h0
      rw [h0]
      grind
    | some P =>
      by_cases hdk : monoDeg cols[k] < d
      · have e := (hB k).1 P hpk hk hdk σ
        unfold cval at e
        rw [← e]
        have : pw cols σ piv k = lval cols σ P := by simp [pw, hpk]
        rw [this]
        grind
      · have hak : α k = 0 := hzero k ⟨hk, by omega⟩ hk (by simp [hpk])
        rw [hak]
        grind
  have step2 : fsum (fun k => α k * cval cols σ piv (B k)) cols.size =
      cval cols σ piv (fun j => fsum (fun k => α k * B k j) cols.size) := by
    unfold cval
    have e1 : (fun k => α k * fsum (fun j => B k j * pw cols σ piv j) cols.size) =
        (fun k => fsum (fun j => α k * B k j * pw cols σ piv j) cols.size) := by
      funext k
      rw [← fsum_mul]
      apply fsum_congr
      intro j _
      grind
    rw [e1, ← fsum_swap]
    apply fsum_congr
    intro j _
    rw [← fsum_mul_right]
  show σ v * p.eval σ = _
  rw [hα σ, step1, step2]

/-- **1 is never a combination of leading pivots**: independence makes every coefficient of the
combination 0, and then echelon makes its right side 0. -/
theorem spanRep_one_false {n : Nat} {cols : Array Mono} {piv : Piv} (hc : GoodCols n cols)
    (hlead : Leads piv) (h : SpanRep cols piv (.const 1)) : False := by
  obtain ⟨α, hα⟩ := h
  have key := coef_indep hc (fun t => psum piv α t cols.size) (2 * rsum piv α cols.size + 2)
    (fun σ => by
      have e1 := hα σ
      rw [cval_eq] at e1
      simp only [Expr.eval] at e1
      grind)
  have hspan : InSpan cols.size piv ⟨0, 0, (rsum piv α cols.size).val⟩ :=
    ⟨α, fun t ht => by rw [key.1 t ht]; exact (cv_zero_iff t).2 (cf_zero t), f3_val _⟩
  have hr := echelon hlead hspan (fun t _ => (cv_zero_iff t).2 (cf_zero t))
  have hr' : rsum piv α cols.size = 0 := by
    have := f3_val (rsum piv α cols.size)
    simp only at hr
    rw [← this]
    exact hr
  have h2 := key.2
  rw [hr'] at h2
  exact absurd h2 (by decide)

/-! ## The edge equation's line, and products of lines -/

theorem cv_unit (j t : Nat) : cv (unitF j) t = if j = t then 1 else 0 := by
  apply Fin.ext
  rw [cv_eq_cf, cf_unit]
  split <;> rfl

theorem fsum_unit {j m : Nat} (hj : j < m) (w : Nat → Fin 3) :
    fsum (fun t => cv (unitF j) t * w t) m = w j := by
  rw [fsum_single hj (fun k _ hk => by rw [cv_unit, if_neg (Ne.symm hk)]; grind)]
  rw [cv_unit, if_pos rfl]
  grind

/-- **The edge line is the edge equation**: its value is (y_a − y_b)² − 1. -/
theorem edge_lval {G : Graph} {cols : Array Mono} {idx : Std.HashMap Mono Nat} {e a b : Nat}
    {L : Line} (h : edgeLine G cols idx e = some L) (he : G.edges[e]? = some (a, b))
    (σ : Nat → Fin 3) : lval cols σ L = (PCTight.E a b).eval σ := by
  obtain ⟨a', b', j1, j2, j3, he', h1, h2, h3, hl1, hl2, hl3, rfl⟩ := edgeLine_some h
  rw [he] at he'
  cases he'
  unfold lval
  simp only
  have hd12 : Dj (addF (unitF j1) (unitF j2)) := dj_add (dj_unit _) (dj_unit _)
  have e1 : fsum (fun t => cv (addF (addF (unitF j1) (unitF j2)) (unitF j3)) t *
        colF cols σ t) cols.size =
      colF cols σ j1 + colF cols σ j2 + colF cols σ j3 := by
    have e0 : (fun t => cv (addF (addF (unitF j1) (unitF j2)) (unitF j3)) t * colF cols σ t) =
        (fun t => (cv (unitF j1) t * colF cols σ t + cv (unitF j2) t * colF cols σ t) +
          cv (unitF j3) t * colF cols σ t) := by
      funext t
      rw [cv_add hd12 (dj_unit _), cv_add (dj_unit _) (dj_unit _)]
      grind
    rw [e0, fsum_add, fsum_add, fsum_unit hl1, fsum_unit hl2, fsum_unit hl3]
  rw [e1]
  have c1 : colF cols σ j1 = σ (min a b) * σ (min a b) := by
    simp only [colF, findCol_spec h1, Option.getD_some, mvalF_sq]
  have c2 : colF cols σ j2 = σ (min a b) * σ (max a b) := by
    simp only [colF, findCol_spec h2, Option.getD_some, mvalF_pair]
  have c3 : colF cols σ j3 = σ (max a b) * σ (max a b) := by
    simp only [colF, findCol_spec h3, Option.getD_some, mvalF_sq]
  rw [c1, c2, c3]
  simp only [PCTight.E, PCTight.Lin, Expr.eval]
  have e2 : f3 1 = 1 := rfl
  rw [e2]
  rcases Nat.le_total a b with hle | hle
  · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
    generalize σ a = x
    generalize σ b = z
    revert x z
    decide
  · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]
    generalize σ a = x
    generalize σ b = z
    revert x z
    decide

theorem dj_disj {f : Form} (h : Dj f) (n : Nat) : Cert.Disj f.1 f.2 n := fun k _ => h k

theorem f3_formSem_add (y : Nat → Nat) (cols : Array Mono) (f g : Form)
    (hf : Cert.Disj f.1 f.2 cols.size) (hg : Cert.Disj g.1 g.2 cols.size) :
    f3 (formSem y cols (addF f g)) = f3 (formSem y cols f) + f3 (formSem y cols g) := by
  rw [← f3_add]
  exact f3_eq_of_mod (formSem_add y cols f g hf hg).1

theorem f3_formSem_scale (y : Nat → Nat) (cols : Array Mono) (c : Nat) (f : Form)
    (hf : Cert.Disj f.1 f.2 cols.size) :
    f3 (formSem y cols (scaleF c f)) = f3 c * f3 (formSem y cols f) := by
  rw [← f3_mul]
  exact f3_eq_of_mod (formSem_scale y cols c f hf).1

/-- **Products**: y_v times a line, as `mulLine` builds it, has value y_v·(the line's value). -/
theorem mul_lval {cols : Array Mono} {idx : Std.HashMap Mono Nat} {v : Nat} {L M : Line}
    (h : mulLine cols idx v L = some M) (σ : Nat → Fin 3) :
    lval cols σ M = σ v * lval cols σ L := by
  unfold mulLine at h
  simp only [Option.bind_eq_bind] at h
  match hf : mulForm cols idx v L cols.size with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    obtain ⟨sf, df⟩ := mulForm_sound cols idx v L (yOf σ) (yOf_lt σ) cols.size f hf
    -- y_v · (form of L), as a value in GF(3)
    have hfv : f3 (formSem (yOf σ) cols f) = σ v * f3 (formSem (yOf σ) cols (L.p, L.q)) := by
      rw [f3_eq_of_mod sf, f3_mul]
      unfold formSem
      rw [show f3 (yOf σ v) = σ v from f3_val (σ v)]
    split at h
    · rename_i hr
      cases h
      rw [lval_eq, lval_eq, f3_add, f3_add, f3_mul, f3_mul]
      have hr0 : f3 L.r = 0 := f3_eq_zero.2 hr
      have hz : f3 0 = 0 := rfl
      have h2 : f3 2 = 2 := rfl
      rw [hr0, hz, h2]
      show f3 (formSem (yOf σ) cols f) + _ = _
      rw [hfv]
      grind
    · rename_i hr
      match hj0 : findCol cols idx [(v, 1)] with
      | none => rw [hj0] at h; cases h
      | some j0 =>
        rw [hj0] at h
        simp only [Option.bind_some] at h
        split at h
        · rename_i hj
          cases h
          rw [lval_eq, lval_eq, f3_add, f3_add, f3_mul, f3_mul]
          have hz : f3 0 = 0 := rfl
          rw [hz]
          show f3 (formSem (yOf σ) cols (addF f (scaleF (3 - L.r % 3) (unitF j0)))) + _ = _
          rw [f3_formSem_add _ _ _ _ df (formSem_scale (yOf σ) cols _ _ (disj_unit _ _)).2,
            f3_formSem_scale _ _ _ _ (disj_unit _ _), formSem_unit _ _ _ hj,
            colVal_of (findCol_spec hj0), hfv]
          have hv1 : f3 (monoVal (yOf σ) [(v, 1)]) = σ v := mvalF_one σ v
          rw [hv1]
          have hneg : f3 (3 - L.r % 3) = 2 * f3 L.r := by
            apply Fin.ext
            simp only [f3, Fin.val_mul]
            have : L.r % 3 < 3 := Nat.mod_lt _ (by omega)
            have h2 : (2 : Fin 3).val = 2 := rfl
            rw [h2]
            omega
          have h2 : f3 2 = 2 := rfl
          rw [hneg, h2]
          grind
        · cases h

end PCLink
