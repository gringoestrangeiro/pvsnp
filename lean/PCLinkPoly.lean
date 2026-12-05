import PCCert

/-!
# Program link: a reduced polynomial is determined by its values

Different reduced polynomials (every exponent 1 or 2) take different values somewhere on
{0, 1, 2}^n. This is what turns the rules' "same values at every point" step
(`PCTight.Derives.congr`) into the program's coefficient-by-coefficient form.

* `indep`: if distinct reduced monomials mᵢ with coefficients cᵢ satisfy Σ cᵢ·mᵢ(y) ≡ 0 (mod 3)
  at every point y with values in {0, 1, 2}, then every cᵢ ≡ 0.
* `line_indep`: the same for a line over the program's columns: if a line's value is 0 at
  every point, all its coefficients and its right side are 0 mod 3.

The proof takes the smallest variable B at a time. Every term is B⁰·A₀ + B¹·A₁ + B²·A₂ with
the Aₑ free of B; evaluating at B = 0, 1, 2 gives A₀ ≡ A₀ + A₁ + A₂ ≡ A₀ + 2A₁ + A₂ ≡ 0, so
each Aₑ vanishes everywhere, and each has one variable fewer.
-/

namespace PCLink

open PCCert
open Integrator (Mono)

/-- A reduced monomial: variables strictly increasing, every exponent 1 or 2. -/
def ValidMono (m : Mono) : Prop :=
  m.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ m, p.2 = 1 ∨ p.2 = 2

/-- Every variable of m lies in [B, N). -/
def VarsIn (B N : Nat) (m : Mono) : Prop := ∀ p ∈ m, B ≤ p.1 ∧ p.1 < N

/-- Σ c · m(y) over the terms. -/
def polyVal (y : Nat → Nat) : List (Nat × Mono) → Nat
  | [] => 0
  | (c, m) :: ts => c * monoVal y m + polyVal y ts

/-- y with its value at B replaced by t. -/
def upd (y : Nat → Nat) (B t : Nat) : Nat → Nat := fun v => if v = B then t else y v

/-- The exponent of B at the head of m (0 when the head is another variable). -/
def headExp (B : Nat) : Mono → Nat
  | (v, e) :: _ => if v = B then e else 0
  | [] => 0

/-- m without B at its head. -/
def headRest (B : Nat) : Mono → Mono
  | (v, e) :: m => if v = B then m else (v, e) :: m
  | [] => []

/-- Put B back. -/
def rebuild (B e : Nat) (m : Mono) : Mono := if e = 0 then m else (B, e) :: m

theorem monoVal_split (y : Nat → Nat) (B : Nat) (m : Mono) :
    monoVal y m = y B ^ headExp B m * monoVal y (headRest B m) := by
  cases m with
  | nil => simp [headExp, headRest, monoVal]
  | cons p m =>
    obtain ⟨v, e⟩ := p
    by_cases h : v = B
    · subst h
      simp [headExp, headRest, monoVal]
    · simp [headExp, headRest, monoVal, h]

theorem headExp_cases {B : Nat} {m : Mono} (hm : ValidMono m) :
    headExp B m = 0 ∨ headExp B m = 1 ∨ headExp B m = 2 := by
  cases m with
  | nil => simp [headExp]
  | cons p m =>
    obtain ⟨v, e⟩ := p
    by_cases h : v = B
    · have he : e = 1 ∨ e = 2 := hm.2 (v, e) (by simp)
      simp only [headExp, h, if_true]
      omega
    · simp [headExp, h]

theorem rebuild_head {B : Nat} {m : Mono} (hm : ValidMono m) :
    rebuild B (headExp B m) (headRest B m) = m := by
  cases m with
  | nil => simp [rebuild, headExp, headRest]
  | cons p m =>
    obtain ⟨v, e⟩ := p
    by_cases h : v = B
    · subst h
      have he : e = 1 ∨ e = 2 := hm.2 (v, e) (by simp)
      have he0 : e ≠ 0 := by omega
      simp [rebuild, headExp, headRest, he0]
    · simp [rebuild, headExp, headRest, h]

theorem headRest_valid {B N : Nat} {m : Mono} (hm : ValidMono m) (hv : VarsIn B N m) :
    ValidMono (headRest B m) ∧ VarsIn (B + 1) N (headRest B m) := by
  cases m with
  | nil => exact ⟨⟨List.Pairwise.nil, by simp [headRest]⟩, by simp [VarsIn, headRest]⟩
  | cons p m =>
    obtain ⟨v, e⟩ := p
    obtain ⟨hpw, hexp⟩ := hm
    rw [List.pairwise_cons] at hpw
    have hv0 : B ≤ v ∧ v < N := hv (v, e) (by simp)
    by_cases h : v = B
    · subst h
      simp only [headRest, if_true]
      refine ⟨⟨hpw.2, fun p hp => hexp p (List.mem_cons_of_mem _ hp)⟩, fun p hp => ?_⟩
      have h1 := hpw.1 p hp
      have h2 := hv p (List.mem_cons_of_mem _ hp)
      omega
    · simp only [headRest, h, if_false]
      refine ⟨⟨List.pairwise_cons.2 hpw, hexp⟩, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · show B + 1 ≤ v ∧ v < N
        omega
      · have h1 := hpw.1 p hp
        have h2 := hv p (List.mem_cons_of_mem _ hp)
        omega

theorem monoVal_upd {B N : Nat} {m : Mono} (hv : VarsIn (B + 1) N m) (y : Nat → Nat) (t : Nat) :
    monoVal (upd y B t) m = monoVal y m := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨v, e⟩ := p
    have hvB : v ≠ B := by
      have : B + 1 ≤ v := (hv (v, e) (by simp)).1
      omega
    simp only [monoVal, upd, hvB, if_false]
    rw [ih (fun p hp => hv p (List.mem_cons_of_mem _ hp))]

/-! ## Splitting the terms by the exponent of B -/

/-- The terms whose monomial carries B with exponent e at its head, with B removed. -/
def part (B e : Nat) (ts : List (Nat × Mono)) : List (Nat × Mono) :=
  (ts.filter (fun t => headExp B t.2 == e)).map (fun t => (t.1, headRest B t.2))

theorem polyVal_part (y : Nat → Nat) (B : Nat) (ts : List (Nat × Mono))
    (hts : ∀ t ∈ ts, ValidMono t.2) :
    polyVal y ts = polyVal y (part B 0 ts) + y B * polyVal y (part B 1 ts) +
      y B ^ 2 * polyVal y (part B 2 ts) := by
  induction ts with
  | nil => simp [part, polyVal]
  | cons t ts ih =>
    obtain ⟨c, m⟩ := t
    have ih' := ih (fun t ht => hts t (List.mem_cons_of_mem _ ht))
    have hcases := headExp_cases (B := B) (hts (c, m) (by simp))
    have hsplit := monoVal_split y B m
    rcases hcases with h | h | h
    · have e0 : part B 0 ((c, m) :: ts) = (c, headRest B m) :: part B 0 ts := by
        simp [part, h]
      have e1 : part B 1 ((c, m) :: ts) = part B 1 ts := by simp [part, h]
      have e2 : part B 2 ((c, m) :: ts) = part B 2 ts := by simp [part, h]
      rw [e0, e1, e2]
      simp only [polyVal]
      rw [ih', hsplit, h, Nat.pow_zero, Nat.one_mul]
      omega
    · have e0 : part B 0 ((c, m) :: ts) = part B 0 ts := by simp [part, h]
      have e1 : part B 1 ((c, m) :: ts) = (c, headRest B m) :: part B 1 ts := by
        simp [part, h]
      have e2 : part B 2 ((c, m) :: ts) = part B 2 ts := by simp [part, h]
      rw [e0, e1, e2]
      simp only [polyVal]
      rw [ih', hsplit, h, Nat.pow_one, Nat.mul_add (y B), Nat.mul_left_comm c (y B)]
      omega
    · have e0 : part B 0 ((c, m) :: ts) = part B 0 ts := by simp [part, h]
      have e1 : part B 1 ((c, m) :: ts) = part B 1 ts := by simp [part, h]
      have e2 : part B 2 ((c, m) :: ts) = (c, headRest B m) :: part B 2 ts := by
        simp [part, h]
      rw [e0, e1, e2]
      simp only [polyVal]
      rw [ih', hsplit, h, Nat.mul_add (y B ^ 2), Nat.mul_left_comm c (y B ^ 2)]
      omega

theorem polyVal_upd {B N : Nat} {ts : List (Nat × Mono)} (h : ∀ t ∈ ts, VarsIn (B + 1) N t.2)
    (y : Nat → Nat) (t : Nat) : polyVal (upd y B t) ts = polyVal y ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨c, m⟩ := p
    simp only [polyVal]
    rw [monoVal_upd (h (c, m) (by simp)), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem mem_part {B e : Nat} {ts : List (Nat × Mono)} {t : Nat × Mono} (ht : t ∈ part B e ts) :
    ∃ s ∈ ts, headExp B s.2 = e ∧ t = (s.1, headRest B s.2) := by
  simp only [part, List.mem_map, List.mem_filter, beq_iff_eq] at ht
  obtain ⟨s, ⟨hs, he⟩, rfl⟩ := ht
  exact ⟨s, hs, he, rfl⟩

theorem part_mem {B : Nat} {ts : List (Nat × Mono)} {s : Nat × Mono} (hs : s ∈ ts) :
    (s.1, headRest B s.2) ∈ part B (headExp B s.2) ts := by
  simp only [part, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨s, ⟨hs, rfl⟩, rfl⟩

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (H : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (d : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact d.imp_of_mem fun hx hy hne hfe => hne (H _ hx _ hy hfe)

theorem part_nodup {B e : Nat} {ts : List (Nat × Mono)} (hv : ∀ t ∈ ts, ValidMono t.2)
    (hnd : (ts.map (·.2)).Nodup) : ((part B e ts).map (·.2)).Nodup := by
  have hsub : ((ts.filter (fun t => headExp B t.2 == e)).map (·.2)).Nodup :=
    hnd.sublist ((List.filter_sublist).map _)
  have heq : (part B e ts).map (·.2) =
      ((ts.filter (fun t => headExp B t.2 == e)).map (·.2)).map (headRest B) := by
    simp [part, List.map_map, Function.comp_def]
  rw [heq]
  refine nodup_map_on ?_ hsub
  intro a ha b hb hab
  simp only [List.mem_map, List.mem_filter, beq_iff_eq] at ha hb
  obtain ⟨s, ⟨hs, hse⟩, rfl⟩ := ha
  obtain ⟨s', ⟨hs', hse'⟩, rfl⟩ := hb
  calc s.2 = rebuild B (headExp B s.2) (headRest B s.2) := (rebuild_head (hv s hs)).symm
    _ = rebuild B (headExp B s'.2) (headRest B s'.2) := by rw [hse, hse', hab]
    _ = s'.2 := rebuild_head (hv s' hs')

/-! ## Independence -/

/-- **Independence.** Distinct reduced monomials with variables in [B, N) whose combination is
0 mod 3 at every point of {0, 1, 2}^N have every coefficient 0 mod 3. -/
theorem indep : ∀ (k B N : Nat), N = B + k → ∀ ts : List (Nat × Mono),
    (∀ t ∈ ts, ValidMono t.2 ∧ VarsIn B N t.2) → (ts.map (·.2)).Nodup →
    (∀ y : Nat → Nat, (∀ v, y v < 3) → polyVal y ts % 3 = 0) →
    ∀ t ∈ ts, t.1 % 3 = 0 := by
  intro k
  induction k with
  | zero =>
    intro B N hN ts hts hnd hv t ht
    have hempty : ∀ s ∈ ts, s.2 = [] := by
      intro s hs
      cases h : s.2 with
      | nil => rfl
      | cons p m =>
        have := (hts s hs).2 p (by rw [h]; simp)
        omega
    match ts, hnd, ht, hv, hempty with
    | [s], _, ht, hv, hempty =>
      have h0 := hv (fun _ => 0) (fun _ => by decide)
      have hs : s.2 = [] := hempty s (by simp)
      obtain ⟨c, m⟩ := s
      simp only at hs
      subst hs
      simp only [polyVal, monoVal] at h0
      rcases List.mem_singleton.1 ht with rfl
      show c % 3 = 0
      omega
    | s :: s' :: rest, hnd, _, _, hempty =>
      exfalso
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inl (by rw [hempty s (by simp), hempty s' (by simp)]))
  | succ k ih =>
    intro B N hN ts hts hnd hv t ht
    have hvalid : ∀ s ∈ ts, ValidMono s.2 := fun s hs => (hts s hs).1
    have hpart : ∀ e, ∀ s ∈ part B e ts, ValidMono s.2 ∧ VarsIn (B + 1) N s.2 := by
      intro e s hs
      obtain ⟨s0, hs0, -, rfl⟩ := mem_part hs
      exact headRest_valid (hts s0 hs0).1 (hts s0 hs0).2
    have hA : ∀ y : Nat → Nat, (∀ v, y v < 3) →
        polyVal y (part B 0 ts) % 3 = 0 ∧ polyVal y (part B 1 ts) % 3 = 0 ∧
        polyVal y (part B 2 ts) % 3 = 0 := by
      intro y hy
      have key : ∀ t, t < 3 → (polyVal y (part B 0 ts) + t * polyVal y (part B 1 ts) +
          t ^ 2 * polyVal y (part B 2 ts)) % 3 = 0 := by
        intro t htt
        have hyt : ∀ v, upd y B t v < 3 := fun v => by
          unfold upd
          split
          · exact htt
          · exact hy v
        have h := hv (upd y B t) hyt
        rw [polyVal_part (upd y B t) B ts hvalid] at h
        have hB : upd y B t B = t := by simp [upd]
        rw [hB, polyVal_upd (fun s hs => (hpart 0 s hs).2),
          polyVal_upd (fun s hs => (hpart 1 s hs).2),
          polyVal_upd (fun s hs => (hpart 2 s hs).2)] at h
        exact h
      have k0 := key 0 (by decide)
      have k1 := key 1 (by decide)
      have k2 := key 2 (by decide)
      simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.one_pow, Nat.reducePow] at k0 k1 k2
      omega
    have hN' : N = (B + 1) + k := by omega
    have hih : ∀ e, e = 0 ∨ e = 1 ∨ e = 2 → ∀ s ∈ part B e ts, s.1 % 3 = 0 := by
      intro e he
      refine ih (B + 1) N hN' (part B e ts) (hpart e) (part_nodup hvalid hnd) (fun y hy => ?_)
      rcases he with rfl | rfl | rfl
      · exact (hA y hy).1
      · exact (hA y hy).2.1
      · exact (hA y hy).2.2
    exact hih (headExp B t.2) (headExp_cases (hvalid t ht)) (t.1, headRest B t.2) (part_mem ht)

/-! ## Lines over the program's columns -/

/-- The terms of a form over the columns, top column first (as `semW` sums them). -/
def formTerms (cols : Array Mono) (f : Form) : Nat → List (Nat × Mono)
  | 0 => []
  | k + 1 => (Cert.coef3 f.1 f.2 k, (cols[k]?).getD []) :: formTerms cols f k

theorem polyVal_formTerms (y : Nat → Nat) (cols : Array Mono) (f : Form) (k : Nat) :
    polyVal y (formTerms cols f k) = semW (colVal y cols) f.1 f.2 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [formTerms, polyVal, semW, colVal, ih]

theorem mem_formTerms {cols : Array Mono} {f : Form} {k : Nat} {t : Nat × Mono}
    (ht : t ∈ formTerms cols f k) :
    ∃ j, j < k ∧ t = (Cert.coef3 f.1 f.2 j, (cols[j]?).getD []) := by
  induction k with
  | zero => cases ht
  | succ k ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨k, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih ht
      exact ⟨j, by omega, rfl⟩

theorem formTerms_mem (cols : Array Mono) (f : Form) {j k : Nat} (hj : j < k) :
    (Cert.coef3 f.1 f.2 j, (cols[j]?).getD []) ∈ formTerms cols f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst h
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- The program's columns: reduced, nonempty, distinct, with variables below n. -/
structure GoodCols (n : Nat) (cols : Array Mono) : Prop where
  valid : ∀ k (h : k < cols.size), ValidMono cols[k] ∧ VarsIn 0 n cols[k]
  nonempty : ∀ k (h : k < cols.size), cols[k] ≠ []
  nodup : cols.toList.Nodup

theorem getD_col {cols : Array Mono} {j : Nat} (hj : j < cols.size) :
    (cols[j]?).getD [] = cols[j] := by
  simp [hj]

theorem formTerms_nodup {n : Nat} {cols : Array Mono} (hc : GoodCols n cols) (f : Form) :
    ∀ k, k ≤ cols.size → ((formTerms cols f k).map (·.2)).Nodup := by
  intro k
  induction k with
  | zero => intro _; exact List.nodup_nil
  | succ k ih =>
    intro hk
    simp only [formTerms, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (by omega)⟩
    intro hmem
    obtain ⟨t, ht, heq⟩ := List.mem_map.1 hmem
    obtain ⟨j, hj, rfl⟩ := mem_formTerms ht
    simp only at heq
    rw [getD_col (by omega), getD_col (by omega)] at heq
    have h1 : cols.toList[j]'(by simp; omega) = cols.toList[k]'(by simp; omega) := by
      simpa using heq
    have := (List.getElem_inj hc.nodup).1 h1
    omega

/-- **A line that is 0 at every point is 0**: all its coefficients and its right side vanish
mod 3. The line's value at y is formSem − r, written formSem + 2·r. -/
theorem line_indep {n : Nat} {cols : Array Mono} (hc : GoodCols n cols) (f : Form) (r : Nat)
    (h : ∀ y : Nat → Nat, (∀ v, y v < 3) → (formSem y cols f + 2 * r) % 3 = 0) :
    (∀ k < cols.size, Cert.coef3 f.1 f.2 k % 3 = 0) ∧ r % 3 = 0 := by
  have hmono : ∀ t ∈ formTerms cols f cols.size,
      t.2 ≠ [] ∧ ValidMono t.2 ∧ VarsIn 0 n t.2 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_formTerms ht
    simp only
    rw [getD_col hj]
    exact ⟨hc.nonempty j hj, hc.valid j hj⟩
  have hall := indep n 0 n (by omega) ((2 * r, []) :: formTerms cols f cols.size)
    (by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp [VarsIn]⟩
      · exact (hmono t ht).2)
    (by
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, formTerms_nodup hc f _ (Nat.le_refl _)⟩
      intro hmem
      obtain ⟨t, ht, heq⟩ := List.mem_map.1 hmem
      exact (hmono t ht).1 heq)
    (by
      intro y hy
      simp only [polyVal, monoVal, polyVal_formTerms]
      have := h y hy
      unfold formSem at this
      omega)
  refine ⟨fun k hk => hall _ (List.mem_cons_of_mem _ (formTerms_mem cols f hk)), ?_⟩
  have := hall (2 * r, []) (List.mem_cons_self ..)
  simp only at this
  omega

end PCLink
