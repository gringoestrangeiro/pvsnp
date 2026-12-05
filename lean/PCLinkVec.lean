import PCLinkPoly

/-!
# Program link: lines as coefficient vectors, and the span of the pivots

The program stores a line as two bitsets (coefficient 1 on the first, 2 on the second) and a
right side. Here a line is read column by column (`cf`), and the program's pivots are treated
as an echelon basis:

* `cf_add`, `cf_scale`, `cf_unit`: the bitset operations act on coefficients as +, · mod 3.
* `lead_spec`: `Nat.log2` of a line's bits is its leading column: nonzero there, zero above.
* `InSpan`: a line is a combination Σ aₖ·Pₖ of the pivot lines (coefficients and right side).
* `echelon`: with each pivot Pₖ leading at column k, a combination with every coefficient 0
  has every aₖ = 0, so its right side is 0. `graded`: if the combination vanishes above
  column ℓ, every aₖ with k > ℓ is 0.
-/

namespace PCLink

open PCCert

/-! ## Coefficients -/

/-- The coefficient of column k, mod 3. -/
def cf (f : Form) (k : Nat) : Nat := Cert.coef3 f.1 f.2 k % 3

theorem cf_lt (f : Form) (k : Nat) : cf f k < 3 := Nat.mod_lt _ (by decide)

/-- Never both bits at one column. -/
def Dj (f : Form) : Prop := ∀ k, (f.1 &&& f.2).testBit k = false

/-- No bits at or above column C. -/
def Low (C : Nat) (f : Form) : Prop := ∀ k, C ≤ k → f.1.testBit k = false ∧ f.2.testBit k = false

theorem cf_add {f g : Form} (hf : Dj f) (hg : Dj g) (k : Nat) :
    cf (addF f g) k = (cf f k + cf g k) % 3 := by
  have h := (Cert.add3_bit f.1 f.2 g.1 g.2 k (hf k) (hg k)).1
  unfold cf addF
  omega

theorem dj_add {f g : Form} (hf : Dj f) (hg : Dj g) : Dj (addF f g) :=
  fun k => (Cert.add3_bit f.1 f.2 g.1 g.2 k (hf k) (hg k)).2

theorem low_add {C : Nat} {f g : Form} (hf : Low C f) (hg : Low C g) : Low C (addF f g) := by
  intro k hk
  obtain ⟨a1, a2⟩ := hf k hk
  obtain ⟨b1, b2⟩ := hg k hk
  simp [addF, Cert.add3, Cert.diff, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, a1, a2, b1, b2]

theorem cf_dbl {f : Form} (hf : Dj f) (k : Nat) : cf (dblF f) k = (2 * cf f k) % 3 := by
  have h := hf k
  simp only [Nat.testBit_and] at h
  unfold cf dblF Cert.coef3
  cases h1 : f.1.testBit k <;> cases h2 : f.2.testBit k <;> simp_all

theorem dj_dbl {f : Form} (hf : Dj f) : Dj (dblF f) := fun k => by
  have := hf k
  simp only [dblF, Nat.testBit_and] at this ⊢
  rw [Bool.and_comm]
  exact this

theorem low_dbl {C : Nat} {f : Form} (hf : Low C f) : Low C (dblF f) := fun k hk =>
  ⟨(hf k hk).2, (hf k hk).1⟩

theorem cf_zero (k : Nat) : cf ((0, 0) : Form) k = 0 := by simp [cf, Cert.coef3]

theorem dj_zero : Dj ((0, 0) : Form) := fun k => by simp

theorem low_zero (C : Nat) : Low C ((0, 0) : Form) := fun k _ => by simp

theorem cf_scale {f : Form} (hf : Dj f) (c k : Nat) : cf (scaleF c f) k = (c * cf f k) % 3 := by
  unfold scaleF
  by_cases h1 : c % 3 = 1
  · rw [if_pos h1, Nat.mul_mod, h1]
    have := cf_lt f k
    unfold cf at *
    omega
  · rw [if_neg h1]
    by_cases h2 : c % 3 = 2
    · rw [if_pos h2, cf_dbl hf, Nat.mul_mod c, h2]
      have := cf_lt f k
      unfold cf at *
      omega
    · rw [if_neg h2, cf_zero]
      have h0 : c % 3 = 0 := by omega
      rw [Nat.mul_mod, h0, Nat.zero_mul]

theorem dj_scale {f : Form} (hf : Dj f) (c : Nat) : Dj (scaleF c f) := by
  unfold scaleF
  split
  · exact hf
  · split
    · exact dj_dbl hf
    · exact dj_zero

theorem low_scale {C : Nat} {f : Form} (hf : Low C f) (c : Nat) : Low C (scaleF c f) := by
  unfold scaleF
  split
  · exact hf
  · split
    · exact low_dbl hf
    · exact low_zero C

theorem cf_unit (j k : Nat) : cf (unitF j) k = if j = k then 1 else 0 := by
  unfold cf unitF Cert.coef3
  rw [Nat.testBit_two_pow]
  by_cases h : j = k <;> simp [h]

theorem dj_unit (j : Nat) : Dj (unitF j) := fun k => by simp [unitF]

theorem low_unit {C j : Nat} (hj : j < C) : Low C (unitF j) := fun k hk => by
  refine ⟨?_, by simp [unitF]⟩
  simp only [unitF, Nat.testBit_two_pow, decide_eq_false_iff_not]
  omega

/-- A column is 0 exactly when neither bit is set. -/
theorem cf_eq_zero {f : Form} (hf : Dj f) (k : Nat) :
    cf f k = 0 ↔ f.1.testBit k = false ∧ f.2.testBit k = false := by
  have h := hf k
  simp only [Nat.testBit_and] at h
  unfold cf Cert.coef3
  cases h1 : f.1.testBit k <;> cases h2 : f.2.testBit k <;> simp_all

/-- **The leading column.** For a line with some bit set, `Nat.log2` of its bits is a column
below C, nonzero there and zero above. -/
theorem lead_spec {C : Nat} {f : Form} (hd : Dj f) (hl : Low C f) (h : f.1 ||| f.2 ≠ 0) :
    Nat.log2 (f.1 ||| f.2) < C ∧ cf f (Nat.log2 (f.1 ||| f.2)) ≠ 0 ∧
      ∀ t, Nat.log2 (f.1 ||| f.2) < t → cf f t = 0 := by
  have htop := Nat.testBit_log2 h
  have habove : ∀ t, Nat.log2 (f.1 ||| f.2) < t → (f.1 ||| f.2).testBit t = false := by
    intro t ht
    apply Nat.testBit_lt_two_pow
    calc f.1 ||| f.2 < 2 ^ (Nat.log2 (f.1 ||| f.2) + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.lt_of_not_le
    intro hC
    obtain ⟨b1, b2⟩ := hl _ hC
    rw [Nat.testBit_or, b1, b2] at htop
    exact Bool.false_ne_true htop
  · intro h0
    obtain ⟨b1, b2⟩ := (cf_eq_zero hd _).1 h0
    rw [Nat.testBit_or, b1, b2] at htop
    exact Bool.false_ne_true htop
  · intro t ht
    have := habove t ht
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
    exact (cf_eq_zero hd t).2 this

/-- A line's bits are empty exactly when every column below C is 0. -/
theorem form_zero_iff {C : Nat} {f : Form} (hd : Dj f) (hl : Low C f) :
    f.1 ||| f.2 = 0 ↔ ∀ k < C, cf f k = 0 := by
  constructor
  · intro h k _
    apply (cf_eq_zero hd k).2
    have : (f.1 ||| f.2).testBit k = false := by rw [h]; exact Nat.zero_testBit k
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit, Nat.testBit_or]
    by_cases hi : i < C
    · obtain ⟨b1, b2⟩ := (cf_eq_zero hd i).1 (h i hi)
      rw [b1, b2]
      rfl
    · obtain ⟨b1, b2⟩ := hl i (by omega)
      rw [b1, b2]
      rfl

/-! ## Values in GF(3) -/

/-- A natural number mod 3, as an element of GF(3). -/
def f3 (x : Nat) : Fin 3 := ⟨x % 3, Nat.mod_lt _ (by decide)⟩

theorem f3_add (x y : Nat) : f3 (x + y) = f3 x + f3 y := by
  apply Fin.ext
  simp only [f3, Fin.val_add]
  omega

theorem f3_mul (x y : Nat) : f3 (x * y) = f3 x * f3 y := by
  apply Fin.ext
  simp only [f3, Fin.val_mul]
  rw [Nat.mul_mod]

theorem f3_mod (x : Nat) : f3 (x % 3) = f3 x := by
  apply Fin.ext
  simp only [f3]
  omega

theorem f3_eq_zero {x : Nat} : f3 x = 0 ↔ x % 3 = 0 := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simpa [f3] using this
  · intro h
    apply Fin.ext
    simp [f3, h]

@[simp] theorem f3_mul_zero (x : Fin 3) : x * 0 = 0 := by revert x; decide
@[simp] theorem f3_zero_mul (x : Fin 3) : 0 * x = 0 := by revert x; decide
@[simp] theorem f3_one_mul (x : Fin 3) : 1 * x = x := by revert x; decide
@[simp] theorem f3_mul_one (x : Fin 3) : x * 1 = x := by revert x; decide
@[simp] theorem f3_add_zero (x : Fin 3) : x + 0 = x := by revert x; decide
@[simp] theorem f3_zero_add (x : Fin 3) : 0 + x = x := by revert x; decide

/-- The coefficient of column k, in GF(3). -/
def cv (f : Form) (k : Nat) : Fin 3 := f3 (Cert.coef3 f.1 f.2 k)

theorem cv_eq_cf (f : Form) (k : Nat) : (cv f k).val = cf f k := rfl

theorem cv_add {f g : Form} (hf : Dj f) (hg : Dj g) (k : Nat) :
    cv (addF f g) k = cv f k + cv g k := by
  apply Fin.ext
  simp only [Fin.val_add, cv_eq_cf, cf_add hf hg]

theorem cv_scale {f : Form} (hf : Dj f) (c k : Nat) : cv (scaleF c f) k = f3 c * cv f k := by
  apply Fin.ext
  simp only [Fin.val_mul, cv_eq_cf, cf_scale hf]
  simp only [f3]
  unfold cf
  rw [Nat.mul_mod, Nat.mod_mod]

theorem cv_zero_iff {f : Form} (k : Nat) : cv f k = 0 ↔ cf f k = 0 := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simpa [cv_eq_cf] using this
  · intro h
    apply Fin.ext
    simpa [cv_eq_cf] using h

/-! ## The span of the pivots -/

/-- The pivot line at each column, if there is one. -/
abbrev Piv := Nat → Option Line

/-- aₖ · (pivot k's coefficient at column t), or 0 without a pivot. -/
def pterm (piv : Piv) (a : Nat → Fin 3) (t k : Nat) : Fin 3 :=
  match piv k with
  | some P => a k * cv (P.p, P.q) t
  | none => 0

/-- aₖ · (pivot k's right side), or 0 without a pivot. -/
def rterm (piv : Piv) (a : Nat → Fin 3) (k : Nat) : Fin 3 :=
  match piv k with
  | some P => a k * f3 P.r
  | none => 0

/-- Σ_{k < m} aₖ · (pivot k at column t). -/
def psum (piv : Piv) (a : Nat → Fin 3) (t : Nat) : Nat → Fin 3
  | 0 => 0
  | m + 1 => psum piv a t m + pterm piv a t m

/-- Σ_{k < m} aₖ · (pivot k's right side). -/
def rsum (piv : Piv) (a : Nat → Fin 3) : Nat → Fin 3
  | 0 => 0
  | m + 1 => rsum piv a m + rterm piv a m

/-- **In the span** of the pivots (over C columns): the line's coefficients and right side are
Σ aₖ·Pₖ for some aₖ in GF(3). -/
def InSpan (C : Nat) (piv : Piv) (L : Line) : Prop :=
  ∃ a : Nat → Fin 3, (∀ t < C, cv (L.p, L.q) t = psum piv a t C) ∧ f3 L.r = rsum piv a C

theorem pterm_add (piv : Piv) (a b : Nat → Fin 3) (c : Fin 3) (t k : Nat) :
    pterm piv (fun i => a i + c * b i) t k = pterm piv a t k + c * pterm piv b t k := by
  unfold pterm
  split <;> grind

theorem rterm_add (piv : Piv) (a b : Nat → Fin 3) (c : Fin 3) (k : Nat) :
    rterm piv (fun i => a i + c * b i) k = rterm piv a k + c * rterm piv b k := by
  unfold rterm
  split <;> grind

theorem psum_add (piv : Piv) (a b : Nat → Fin 3) (c : Fin 3) (t m : Nat) :
    psum piv (fun i => a i + c * b i) t m = psum piv a t m + c * psum piv b t m := by
  induction m with
  | zero => simp [psum]
  | succ m ih =>
    simp only [psum, ih, pterm_add]
    grind

theorem rsum_add (piv : Piv) (a b : Nat → Fin 3) (c : Fin 3) (m : Nat) :
    rsum piv (fun i => a i + c * b i) m = rsum piv a m + c * rsum piv b m := by
  induction m with
  | zero => simp [rsum]
  | succ m ih =>
    simp only [rsum, ih, rterm_add]
    grind

/-- A combination L₁ + c·L₂ of two lines in the span is in the span. -/
theorem span_comb {C : Nat} {piv : Piv} {L₁ L₂ : Line} (h₁ : InSpan C piv L₁)
    (h₂ : InSpan C piv L₂) (hd₁ : Dj (L₁.p, L₁.q)) (hd₂ : Dj (L₂.p, L₂.q)) (c : Nat) :
    InSpan C piv ⟨(addF (L₁.p, L₁.q) (scaleF c (L₂.p, L₂.q))).1,
      (addF (L₁.p, L₁.q) (scaleF c (L₂.p, L₂.q))).2, L₁.r + c * L₂.r⟩ := by
  obtain ⟨a, ha, hr⟩ := h₁
  obtain ⟨b, hb, hr'⟩ := h₂
  refine ⟨fun i => a i + f3 c * b i, fun t ht => ?_, ?_⟩
  · rw [psum_add, ← ha t ht, ← hb t ht]
    show cv (addF (L₁.p, L₁.q) (scaleF c (L₂.p, L₂.q))) t = _
    rw [cv_add hd₁ (dj_scale hd₂ c), cv_scale hd₂]
  · rw [rsum_add, ← hr, ← hr', f3_add, f3_mul]

/-- A pivot line is in the span. -/
theorem span_pivot {C : Nat} {piv : Piv} {k : Nat} {P : Line} (hk : k < C) (h : piv k = some P) :
    InSpan C piv P := by
  refine ⟨fun i => if i = k then 1 else 0, fun t _ => ?_, ?_⟩
  · have key : ∀ m, psum piv (fun i => if i = k then 1 else 0) t m =
        if k < m then cv (P.p, P.q) t else 0 := by
      intro m
      induction m with
      | zero => simp [psum]
      | succ m ih =>
        simp only [psum, ih, pterm]
        by_cases hm : m = k
        · subst hm
          simp [h]
        · have h1 : (k < m + 1) ↔ (k < m) := by omega
          cases piv m <;> simp [hm, h1]
    rw [key, if_pos hk]
  · have key : ∀ m, rsum piv (fun i => if i = k then 1 else 0) m =
        if k < m then f3 P.r else 0 := by
      intro m
      induction m with
      | zero => simp [rsum]
      | succ m ih =>
        simp only [rsum, ih, rterm]
        by_cases hm : m = k
        · subst hm
          simp [h]
        · have h1 : (k < m + 1) ↔ (k < m) := by omega
          cases piv m <;> simp [hm, h1]
    rw [key, if_pos hk]

/-- More pivots, same span: a line in the span of `piv` is in the span of any `piv'` that
agrees with `piv` wherever `piv` has a pivot. -/
theorem span_mono {C : Nat} {piv piv' : Piv} (hsub : ∀ k P, piv k = some P → piv' k = some P)
    {L : Line} (h : InSpan C piv L) : InSpan C piv' L := by
  obtain ⟨a, ha, hr⟩ := h
  let a' : Nat → Fin 3 := fun i => if (piv i).isSome then a i else 0
  have hp : ∀ t i, pterm piv' a' t i = pterm piv a t i := by
    intro t i
    unfold pterm
    cases hpi : piv i with
    | none =>
      cases piv' i <;> simp [a', hpi]
    | some P =>
      rw [hsub i P hpi]
      simp [a', hpi]
  have hq : ∀ i, rterm piv' a' i = rterm piv a i := by
    intro i
    unfold rterm
    cases hpi : piv i with
    | none =>
      cases piv' i <;> simp [a', hpi]
    | some P =>
      rw [hsub i P hpi]
      simp [a', hpi]
  have hps : ∀ t m, psum piv' a' t m = psum piv a t m := by
    intro t m
    induction m with
    | zero => rfl
    | succ m ih => simp only [psum, ih, hp]
  have hrs : ∀ m, rsum piv' a' m = rsum piv a m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp only [rsum, ih, hq]
  exact ⟨a', fun t ht => by rw [hps, ha t ht], by rw [hrs, hr]⟩

/-! ## Echelon -/

/-- Each pivot leads at its own column: nonzero there, zero above. -/
def Leads (piv : Piv) : Prop :=
  ∀ k P, piv k = some P → cv (P.p, P.q) k ≠ 0 ∧ ∀ t, k < t → cv (P.p, P.q) t = 0

/-- Terms from K up to m vanish: the sum up to m is the sum up to K. -/
theorem psum_tail (piv : Piv) (a : Nat → Fin 3) (t K : Nat) :
    ∀ m, K ≤ m → (∀ k, K ≤ k → k < m → pterm piv a t k = 0) → psum piv a t m = psum piv a t K := by
  intro m
  induction m with
  | zero =>
    intro hK _
    have : K = 0 := by omega
    subst this
    rfl
  | succ m ih =>
    intro hK hz
    by_cases hKm : K = m + 1
    · subst hKm
      rfl
    · have h1 := ih (by omega) (fun k hk hkm => hz k hk (by omega))
      simp only [psum, h1, hz m (by omega) (by omega)]
      grind

theorem rsum_tail (piv : Piv) (a : Nat → Fin 3) (K : Nat) :
    ∀ m, K ≤ m → (∀ k, K ≤ k → k < m → rterm piv a k = 0) → rsum piv a m = rsum piv a K := by
  intro m
  induction m with
  | zero =>
    intro hK _
    have : K = 0 := by omega
    subst this
    rfl
  | succ m ih =>
    intro hK hz
    by_cases hKm : K = m + 1
    · subst hKm
      rfl
    · have h1 := ih (by omega) (fun k hk hkm => hz k hk (by omega))
      simp only [rsum, h1, hz m (by omega) (by omega)]
      grind

theorem mul_eq_zero_f3 {x y : Fin 3} (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
  revert x y
  decide

/-- **Graded echelon.** If a combination of leading pivots is zero at every column above ℓ
(below C), then every coefficient on a pivot above ℓ is 0. -/
theorem graded {C : Nat} {piv : Piv} (hl : Leads piv) (a : Nat → Fin 3) (ℓ : Nat)
    (hz : ∀ t, ℓ < t → t < C → psum piv a t C = 0) :
    ∀ k, ℓ < k → k < C → (piv k).isSome → a k = 0 := by
  -- downward: from the top column to ℓ + 1
  have step : ∀ j, ∀ k, ℓ < k → k < C → C ≤ k + j → (piv k).isSome → a k = 0 := by
    intro j
    induction j with
    | zero => intro k _ hk hC _; omega
    | succ j ih =>
      intro k hℓ hk hC hs
      -- every pivot above k has coefficient 0
      have habove : ∀ k', k < k' → k' < C → pterm piv a k k' = 0 := by
        intro k' hkk' hk'C
        unfold pterm
        cases hp : piv k' with
        | none => rfl
        | some P =>
          rw [ih k' (by omega) hk'C (by omega) (by simp [hp])]
          simp
      -- every pivot below k is 0 at column k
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
      have hcol := hz k hℓ hk
      rw [h1] at hcol
      simp only [psum, h2] at hcol
      obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hs
      unfold pterm at hcol
      rw [hP] at hcol
      exact mul_eq_zero_f3 (hl k P hP).1 (by simpa using hcol)
  intro k hℓ hk hs
  exact step C k hℓ hk (by omega) hs

/-- **Echelon.** A line in the span whose coefficients are all 0 has right side 0. -/
theorem echelon {C : Nat} {piv : Piv} (hl : Leads piv) {L : Line} (h : InSpan C piv L)
    (hz : ∀ t < C, cv (L.p, L.q) t = 0) : f3 L.r = 0 := by
  obtain ⟨a, ha, hr⟩ := h
  -- graded from below column 0: use ℓ with "every column": shift by one
  have hall : ∀ k, k < C → (piv k).isSome → a k = 0 := by
    intro k hk hs
    -- columns are ≥ 0; apply `graded` on the shifted family
    have key : ∀ j, ∀ k, k < C → C ≤ k + j → (piv k).isSome → a k = 0 := by
      intro j
      induction j with
      | zero => intro k hk hC _; omega
      | succ j ih =>
        intro k hk hC hs
        have habove : ∀ k', k < k' → k' < C → pterm piv a k k' = 0 := by
          intro k' hkk' hk'C
          unfold pterm
          cases hp : piv k' with
          | none => rfl
          | some P =>
            rw [ih k' hk'C (by omega) (by simp [hp])]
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
        have hcol := ha k hk
        rw [hz k hk, h1] at hcol
        simp only [psum, h2] at hcol
        obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hs
        unfold pterm at hcol
        rw [hP] at hcol
        exact mul_eq_zero_f3 (hl k P hP).1 (by simpa using hcol.symm)
    exact key C k hk (by omega) hs
  have hrz : rsum piv a C = rsum piv a 0 := rsum_tail piv a 0 C (by omega) (fun k _ hk => by
    unfold rterm
    cases hp : piv k with
    | none => rfl
    | some P =>
      rw [hall k hk (by simp [hp])]
      simp)
  rw [hr, hrz]
  rfl

end PCLink
