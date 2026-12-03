import ResearchClaims

/-!
# 36 divides the root determinant

`global_descent_determinant.md` (section "Universal divisibility at 2 and 3") states that every
`3 × 3` integer root array with additive cubes, `x_ij³ + x_00³ = x_i0³ + x_0j³`, has
`36 ∣ det X`, and `81 ∣ det X` when all nine roots are prime to 3.  Both are proved here for the
actual `Matrix.det`, with no positivity, ordering or distinctness assumption:
`thirtysix_dvd_det`, `eightyone_dvd_det`, and `sortedRootGrid_det` for `SortedRootGrid`.

Method.  Row and column operations (`det_row_op`, `det_col_op`) extract one factor per
congruent pair.  At `p = 2` the roots are additive modulo 2, so two rows and two columns agree
modulo 2, and the shared mixed difference is divisible by 4 (`mixed_four`).  At `p = 3` either a
pair of rows and a pair of columns agree, with mixed difference divisible by 9 (`mixed_nine`), or
the cubes modulo 9 force a whole axis to agree modulo 3 (`forced`).  For units, cubes modulo 9
force one whole axis to agree (`unit_square`); the row differences divided by 3 then make two
congruent columns proportional modulo 3 (`unit_step`), which gives the fourth factor 3.

The original check used the pinned Formal Conjectures environment for the modules
`ResearchClaims RootDeterminantDivisibility`.
-/

namespace OMA.SemiMagicCubes.RootDeterminant

open Matrix ResearchClaims

/-- Additive cubes, `x_ij³ + x_00³ = x_i0³ + x_0j³`, for an integer root array. -/
def AdditiveCubes (X : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀ i j, X i j ^ 3 + X 0 0 ^ 3 = X i 0 ^ 3 + X 0 j ^ 3

variable {X : Matrix (Fin 3) (Fin 3) ℤ}

theorem AdditiveCubes.rect (h : AdditiveCubes X) (i k j l : Fin 3) :
    X i j ^ 3 + X k l ^ 3 = X k j ^ 3 + X i l ^ 3 := by
  have := h i j; have := h k l; have := h k j; have := h i l; linarith

theorem AdditiveCubes.transpose (h : AdditiveCubes X) : AdditiveCubes Xᵀ := by
  intro i j
  simp only [transpose_apply]
  have := h j i
  linarith

/-! ## Residues -/

theorem two_dvd_cube_sub (x : ℤ) : 2 ∣ x ^ 3 - x := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  generalize (x : ZMod 2) = y
  revert y
  decide

theorem three_dvd_cube_sub (x : ℤ) : 3 ∣ x ^ 3 - x := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  generalize (x : ZMod 3) = y
  revert y
  decide

/-- A cube modulo 9 is determined by the root modulo 3. -/
theorem cube_mod_nine (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 3 % 9 = 0) ∨ (x % 3 = 1 ∧ x ^ 3 % 9 = 1) ∨ (x % 3 = 2 ∧ x ^ 3 % 9 = 8) := by
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℤ, x = 3 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨x / 3, x % 3, by omega, by omega⟩
  have e : (3 * q + r) ^ 3 = r ^ 3 + 9 * (3 * q ^ 3 + 3 * q ^ 2 * r + q * r ^ 2) := by ring
  generalize 3 * q ^ 3 + 3 * q ^ 2 * r + q * r ^ 2 = K at e
  generalize (3 * q + r) ^ 3 = C at e ⊢
  rcases hr with rfl | rfl | rfl <;> norm_num at e <;> omega

/-- When cubing is the identity modulo `p`, congruent first entries make two rows congruent. -/
theorem row_congr {p : ℤ} (hp : ∀ x : ℤ, p ∣ x ^ 3 - x) (h : AdditiveCubes X) {i k : Fin 3}
    (h0 : p ∣ X k 0 - X i 0) (m : Fin 3) : p ∣ X k m - X i m := by
  have e : X k m - X i m = (X k 0 - X i 0) - (X k m ^ 3 - X k m) + (X i m ^ 3 - X i m) +
      (X k 0 ^ 3 - X k 0) - (X i 0 ^ 3 - X i 0) := by
    linarith [h.rect i k m 0]
  rw [e]
  exact dvd_sub (dvd_add (dvd_add (dvd_sub h0 (hp _)) (hp _)) (hp _)) (hp _)

theorem col_congr {p : ℤ} (hp : ∀ x : ℤ, p ∣ x ^ 3 - x) (h : AdditiveCubes X) {j l : Fin 3}
    (h0 : p ∣ X 0 l - X 0 j) (m : Fin 3) : p ∣ X m l - X m j := by
  simpa using row_congr hp h.transpose (i := j) (k := l) (by simpa using h0) m

/-! ## Mixed differences of congruent rectangles -/

theorem mixed_four {a b c d : ℤ} (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) (hb : 2 ∣ b - a)
    (hc : 2 ∣ c - a) (hd : 2 ∣ d - a) : 4 ∣ a + d - b - c := by
  obtain ⟨β, hβ⟩ := hb
  obtain ⟨γ, hγ⟩ := hc
  obtain ⟨δ, hδ⟩ := hd
  obtain rfl : b = a + 2 * β := by linarith
  obtain rfl : c = a + 2 * γ := by linarith
  obtain rfl : d = a + 2 * δ := by linarith
  suffices h2 : 2 ∣ δ - β - γ by
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, by linarith⟩
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' a
  · have e : (8 : ℤ) * (3 * q ^ 2 * (δ - β - γ) + 3 * q * (δ ^ 2 - β ^ 2 - γ ^ 2) +
        (δ ^ 3 - β ^ 3 - γ ^ 3)) = 8 * 0 := by linear_combination h
    have e2 := congrArg (Int.cast : ℤ → ZMod 2) (mul_left_cancel₀ (by norm_num) e)
    push_cast at e2
    have key : ∀ q δ β γ : ZMod 2, 3 * q ^ 2 * (δ - β - γ) + 3 * q * (δ ^ 2 - β ^ 2 - γ ^ 2) +
        (δ ^ 3 - β ^ 3 - γ ^ 3) = 0 → δ - β - γ = 0 := by decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact key _ _ _ _ e2)
  · have e : 2 * (3 * (δ - β - γ) + 2 * (6 * ((q ^ 2 + q) * (δ - β - γ)) +
        3 * ((2 * q + 1) * (δ ^ 2 - β ^ 2 - γ ^ 2)) + 2 * (δ ^ 3 - β ^ 3 - γ ^ 3))) = 0 := by
      linear_combination h
    generalize (q ^ 2 + q) * (δ - β - γ) = A at e
    generalize (2 * q + 1) * (δ ^ 2 - β ^ 2 - γ ^ 2) = B at e
    generalize δ ^ 3 - β ^ 3 - γ ^ 3 = C at e
    omega

theorem mixed_nine {a b c d : ℤ} (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) (hb : 3 ∣ b - a)
    (hc : 3 ∣ c - a) (hd : 3 ∣ d - a) : 9 ∣ a + d - b - c := by
  obtain ⟨β, hβ⟩ := hb
  obtain ⟨γ, hγ⟩ := hc
  obtain ⟨δ, hδ⟩ := hd
  obtain rfl : b = a + 3 * β := by linarith
  obtain rfl : c = a + 3 * γ := by linarith
  obtain rfl : d = a + 3 * δ := by linarith
  suffices h3 : 3 ∣ δ - β - γ by
    obtain ⟨t, ht⟩ := h3
    exact ⟨t, by linarith⟩
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℤ, a = 3 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨a / 3, a % 3, by omega, by omega⟩
  rcases hr with rfl | rfl | rfl
  · have e : (27 : ℤ) * (3 * q ^ 2 * (δ - β - γ) + 3 * q * (δ ^ 2 - β ^ 2 - γ ^ 2) +
        (δ ^ 3 - β ^ 3 - γ ^ 3)) = 27 * 0 := by linear_combination h
    have e2 := congrArg (Int.cast : ℤ → ZMod 3) (mul_left_cancel₀ (by norm_num) e)
    push_cast at e2
    have key : ∀ q δ β γ : ZMod 3, 3 * q ^ 2 * (δ - β - γ) + 3 * q * (δ ^ 2 - β ^ 2 - γ ^ 2) +
        (δ ^ 3 - β ^ 3 - γ ^ 3) = 0 → δ - β - γ = 0 := by decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact key _ _ _ _ e2)
  · have e : 9 * (δ - β - γ + 3 * ((3 * q ^ 2 + 2 * q) * (δ - β - γ) +
        (3 * q + 1) * (δ ^ 2 - β ^ 2 - γ ^ 2) + (δ ^ 3 - β ^ 3 - γ ^ 3))) = 0 := by
      linear_combination h
    generalize (3 * q ^ 2 + 2 * q) * (δ - β - γ) = A at e
    generalize (3 * q + 1) * (δ ^ 2 - β ^ 2 - γ ^ 2) = B at e
    generalize δ ^ 3 - β ^ 3 - γ ^ 3 = C at e
    omega
  · have e : 9 * (δ - β - γ + 3 * ((3 * q ^ 2 + 4 * q + 1) * (δ - β - γ) +
        (3 * q + 2) * (δ ^ 2 - β ^ 2 - γ ^ 2) + (δ ^ 3 - β ^ 3 - γ ^ 3))) = 0 := by
      linear_combination h
    generalize (3 * q ^ 2 + 4 * q + 1) * (δ - β - γ) = A at e
    generalize (3 * q + 2) * (δ ^ 2 - β ^ 2 - γ ^ 2) = B at e
    generalize δ ^ 3 - β ^ 3 - γ ^ 3 = C at e
    omega

/-! ## Determinant operations -/

/-- Replacing row `k` by `(row k + c · row i) / p`. -/
theorem det_row_op {p c : ℤ} {i k : Fin 3} (hik : k ≠ i) {T : Fin 3 → ℤ}
    (hT : ∀ m, X k m + c * X i m = p * T m) : X.det = p * (X.updateRow k T).det := by
  have e : X k + c • X i = p • T := funext fun m => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hT m
  rw [← det_updateRow_smul, ← e, det_updateRow_add_smul_self X hik c]

/-- Replacing column `l` by `(column l + c · column j) / p`. -/
theorem det_col_op {p c : ℤ} {j l : Fin 3} (hjl : l ≠ j) {V : Fin 3 → ℤ}
    (hV : ∀ m, X m l + c * X m j = p * V m) : X.det = p * (X.updateCol l V).det := by
  have := det_row_op (X := Xᵀ) hjl (T := V) (fun m => by simpa using hV m)
  rw [det_transpose] at this
  rw [this, ← det_transpose (X.updateCol l V)]
  congr 2
  have := updateCol_transpose (M := Xᵀ) (i := l) (b := V)
  rw [transpose_transpose] at this
  rw [this, transpose_transpose]

/-- Two congruent rows and two congruent columns modulo `p`, with shared mixed difference
divisible by `p²`. -/
theorem det_dvd_of_pair {p : ℤ} (hp : p ≠ 0) {i k j l : Fin 3} (hik : k ≠ i) (hjl : l ≠ j)
    (hrow : ∀ m, p ∣ X k m - X i m) (hcol : ∀ m, p ∣ X m l - X m j)
    (hmix : p ^ 2 ∣ X i j + X k l - X i l - X k j) : p ^ 2 ∣ X.det := by
  choose T hT using hrow
  have h1 := det_row_op (p := p) (c := -1) hik (T := T) (fun m => by linarith [hT m])
  have hY : ∀ m, p ∣ X.updateRow k T m l - X.updateRow k T m j := by
    intro m
    by_cases hm : m = k
    · rw [hm, updateRow_self]
      have e : p * (T l - T j) = X i j + X k l - X i l - X k j := by
        linarith [hT l, hT j]
      rw [← e, pow_two] at hmix
      exact (mul_dvd_mul_iff_left hp).mp hmix
    · rw [updateRow_ne hm]
      exact hcol m
  choose V hV using hY
  have h2 := det_col_op (X := X.updateRow k T) (p := p) (c := -1) hjl (V := V)
    (fun m => by linarith [hV m])
  rw [h1, h2, ← mul_assoc, ← pow_two]
  exact dvd_mul_right _ _

/-- Columns 1 and 2 both congruent to column 0 modulo `p`. -/
theorem det_dvd_of_cols {p : ℤ} (h1 : ∀ m, p ∣ X m 1 - X m 0) (h2 : ∀ m, p ∣ X m 2 - X m 0) :
    p ^ 2 ∣ X.det := by
  choose V hV using h1
  choose W hW using h2
  have e1 := det_col_op (p := p) (c := -1) (j := 0) (l := 1) (by decide) (V := V)
    (fun m => by linarith [hV m])
  have e2 := det_col_op (X := X.updateCol 1 V) (p := p) (c := -1) (j := 0) (l := 2) (by decide)
    (V := W) (fun m => by
      rw [updateCol_ne (show (2 : Fin 3) ≠ 1 by decide),
        updateCol_ne (show (0 : Fin 3) ≠ 1 by decide)]
      linarith [hW m])
  rw [e1, e2, ← mul_assoc, ← pow_two]
  exact dvd_mul_right _ _

theorem det_dvd_of_rows {p : ℤ} (h1 : ∀ m, p ∣ X 1 m - X 0 m) (h2 : ∀ m, p ∣ X 2 m - X 0 m) :
    p ^ 2 ∣ X.det := by
  rw [← det_transpose]
  exact det_dvd_of_cols (X := Xᵀ) (by simpa using h1) (by simpa using h2)

/-! ## The factor 4 -/

theorem four_dvd_det (h : AdditiveCubes X) : 4 ∣ X.det := by
  have pair (i k j l : Fin 3) (hik : k ≠ i) (hjl : l ≠ j) (hr : 2 ∣ X k 0 - X i 0)
      (hc : 2 ∣ X 0 l - X 0 j) : 4 ∣ X.det := by
    have hrow := row_congr two_dvd_cube_sub h hr
    have hcol := col_congr two_dvd_cube_sub h hc
    have hd : 2 ∣ X k l - X i j := by
      have e : X k l - X i j = (X k l - X k j) + (X k j - X i j) := by ring
      rw [e]
      exact dvd_add (hcol k) (hrow j)
    have hmix := mixed_four (h.rect i k j l) (hrow j) (hcol i) hd
    have := det_dvd_of_pair (p := 2) (by norm_num) hik hjl hrow hcol
      (by convert hmix using 1 <;> ring)
    norm_num at this
    exact this
  have r : 2 ∣ X 1 0 - X 0 0 ∨ 2 ∣ X 2 0 - X 0 0 ∨ 2 ∣ X 2 0 - X 1 0 := by omega
  have c : 2 ∣ X 0 1 - X 0 0 ∨ 2 ∣ X 0 2 - X 0 0 ∨ 2 ∣ X 0 2 - X 0 1 := by omega
  rcases r with r | r | r <;> rcases c with c | c | c <;>
    exact pair _ _ _ _ (by decide) (by decide) r c

/-! ## The factor 9 -/

/-- If the first entries of the rows are pairwise incongruent modulo 3, cubes modulo 9 force
every other column to start congruent to the first. -/
theorem forced {a0 a1 a2 b c1 c2 : ℤ} (h1 : c1 ^ 3 + a0 ^ 3 = a1 ^ 3 + b ^ 3)
    (h2 : c2 ^ 3 + a0 ^ 3 = a2 ^ 3 + b ^ 3) (d1 : ¬ 3 ∣ a1 - a0) (d2 : ¬ 3 ∣ a2 - a0)
    (d3 : ¬ 3 ∣ a2 - a1) : 3 ∣ b - a0 := by
  have := cube_mod_nine a0
  have := cube_mod_nine a1
  have := cube_mod_nine a2
  have := cube_mod_nine b
  have := cube_mod_nine c1
  have := cube_mod_nine c2
  omega

theorem nine_dvd_det (h : AdditiveCubes X) : 9 ∣ X.det := by
  have pair (i k j l : Fin 3) (hik : k ≠ i) (hjl : l ≠ j) (hr : 3 ∣ X k 0 - X i 0)
      (hc : 3 ∣ X 0 l - X 0 j) : 9 ∣ X.det := by
    have hrow := row_congr three_dvd_cube_sub h hr
    have hcol := col_congr three_dvd_cube_sub h hc
    have hd : 3 ∣ X k l - X i j := by
      have e : X k l - X i j = (X k l - X k j) + (X k j - X i j) := by ring
      rw [e]
      exact dvd_add (hcol k) (hrow j)
    have hmix := mixed_nine (h.rect i k j l) (hrow j) (hcol i) hd
    have := det_dvd_of_pair (p := 3) (by norm_num) hik hjl hrow hcol
      (by convert hmix using 1 <;> ring)
    norm_num at this
    exact this
  by_cases hr : 3 ∣ X 1 0 - X 0 0 ∨ 3 ∣ X 2 0 - X 0 0 ∨ 3 ∣ X 2 0 - X 1 0
  · by_cases hc : 3 ∣ X 0 1 - X 0 0 ∨ 3 ∣ X 0 2 - X 0 0 ∨ 3 ∣ X 0 2 - X 0 1
    · rcases hr with r | r | r <;> rcases hc with c | c | c <;>
        exact pair _ _ _ _ (by decide) (by decide) r c
    · simp only [not_or] at hc
      obtain ⟨c1, c2, c3⟩ := hc
      have f (i : Fin 3) : 3 ∣ X i 0 - X 0 0 :=
        forced (b := X i 0) (c1 := X i 1) (c2 := X i 2) (by linarith [h i 1])
          (by linarith [h i 2]) c1 c2 c3
      have := det_dvd_of_rows (p := 3) (row_congr three_dvd_cube_sub h (f 1))
        (row_congr three_dvd_cube_sub h (f 2))
      norm_num at this
      exact this
  · simp only [not_or] at hr
    obtain ⟨r1, r2, r3⟩ := hr
    have f (j : Fin 3) : 3 ∣ X 0 j - X 0 0 :=
      forced (b := X 0 j) (c1 := X 1 j) (c2 := X 2 j) (by linarith [h 1 j])
        (by linarith [h 2 j]) r1 r2 r3
    have := det_dvd_of_cols (p := 3) (col_congr three_dvd_cube_sub h (f 1))
      (col_congr three_dvd_cube_sub h (f 2))
    norm_num at this
    exact this

/-- Every `3 × 3` integer root array with additive cubes has `36 ∣ det`. -/
theorem thirtysix_dvd_det (h : AdditiveCubes X) : 36 ∣ X.det := by
  have := four_dvd_det h
  have := nine_dvd_det h
  omega

/-! ## The factor 81 for units -/

/-- For units, two rows and two columns cannot both start incongruent modulo 3. -/
theorem unit_square {a b c d : ℤ} (e : d ^ 3 + a ^ 3 = b ^ 3 + c ^ 3) (_ha : ¬ 3 ∣ a)
    (_hb : ¬ 3 ∣ b) (hc : ¬ 3 ∣ c) (hd : ¬ 3 ∣ d) (hab : ¬ 3 ∣ b - a) (hac : ¬ 3 ∣ c - a) :
    False := by
  have := cube_mod_nine a
  have := cube_mod_nine b
  have := cube_mod_nine c
  have := cube_mod_nine d
  omega

theorem unit_sq {x : ℤ} (hx : ¬ 3 ∣ x) : ∃ b, x ^ 2 = 1 + 3 * b := by
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r : ℤ, x = 3 * q + r ∧ (r = 1 ∨ r = 2) :=
    ⟨x / 3, x % 3, by omega, by omega⟩
  rcases hr with rfl | rfl
  · exact ⟨3 * q ^ 2 + 2 * q, by ring⟩
  · exact ⟨3 * q ^ 2 + 4 * q + 1, by ring⟩

/-- In a row congruent to the first one, the second difference along two congruent columns is
proportional to the first difference modulo 3. -/
theorem unit_step {x k u v b : ℤ} (hb : x ^ 2 = 1 + 3 * b)
    (e : (x + 3 * u) ^ 3 + (x + 3 * k) ^ 3 = x ^ 3 + (x + 3 * k + 3 * v) ^ 3) :
    ∃ s, v = u + 3 * s ∧ 3 ∣ s - x * k * u := by
  have e1 : 9 * (u - v) = 9 * (3 * ((b + 2 * x * k + 3 * k ^ 2) * v + (x + 3 * k) * v ^ 2 +
      v ^ 3 - b * u - x * u ^ 2 - u ^ 3)) := by
    linear_combination e - 9 * u * hb + 9 * v * hb
  obtain ⟨s, hs⟩ : 3 ∣ v - u := by
    have := mul_left_cancel₀ (by norm_num) e1
    exact ⟨-((b + 2 * x * k + 3 * k ^ 2) * v + (x + 3 * k) * v ^ 2 + v ^ 3 - b * u -
      x * u ^ 2 - u ^ 3), by linarith⟩
  obtain rfl : v = u + 3 * s := by linarith
  refine ⟨s, rfl, ?_⟩
  have e2 : 27 * (s - x * k * u) = 27 * (3 * (-(b * s) - x * k * u - (2 * x * k * s +
      k ^ 2 * u + 3 * k ^ 2 * s + 2 * x * u * s + 3 * x * s ^ 2 + k * u ^ 2 + 6 * k * u * s +
      9 * k * s ^ 2 + 3 * u ^ 2 * s + 9 * u * s ^ 2 + 9 * s ^ 3))) := by
    linear_combination (-1) * e + (-27 * s) * hb
  exact ⟨_, mul_left_cancel₀ (by norm_num) e2⟩

/-- All rows congruent modulo 3 and units in the first row: `81 ∣ det`. -/
theorem eightyone_of_rows (h : AdditiveCubes X) (hu : ∀ i j, ¬ 3 ∣ X i j)
    (hr1 : 3 ∣ X 1 0 - X 0 0) (hr2 : 3 ∣ X 2 0 - X 0 0) : 81 ∣ X.det := by
  choose U1 hU1 using row_congr three_dvd_cube_sub h hr1
  choose U2 hU2 using row_congr three_dvd_cube_sub h hr2
  have core (j l : Fin 3) (hjl : l ≠ j) (hc : 3 ∣ X 0 l - X 0 j) : 81 ∣ X.det := by
    obtain ⟨k, hk⟩ := hc
    obtain ⟨b, hb⟩ := unit_sq (hu 0 j)
    have row (U : Fin 3 → ℤ) (i : Fin 3) (hU : ∀ m, X i m - X 0 m = 3 * U m) :
        ∃ s, U l = U j + 3 * s ∧ 3 ∣ s - X 0 j * k * U j := by
      apply unit_step hb
      have e := h.rect i 0 j l
      rw [show X i j = X 0 j + 3 * U j by linarith [hU j],
        show X i l = X 0 j + 3 * k + 3 * U l by linarith [hU l],
        show X 0 l = X 0 j + 3 * k by linarith] at e
      linarith
    obtain ⟨s1, hs1, w1, hw1⟩ := row U1 1 hU1
    obtain ⟨s2, hs2, w2, hw2⟩ := row U2 2 hU2
    -- rows 1 and 2 minus row 0, divided by 3
    have d1 := det_row_op (X := X) (p := 3) (c := -1) (i := 0) (k := 1) (by decide) (T := U1)
      (fun m => by linarith [hU1 m])
    set X1 := X.updateRow 1 U1 with hX1
    have d2 := det_row_op (X := X1) (p := 3) (c := -1) (i := 0) (k := 2) (by decide) (T := U2)
      (fun m => by
        rw [hX1, updateRow_ne (show (2 : Fin 3) ≠ 1 by decide),
          updateRow_ne (show (0 : Fin 3) ≠ 1 by decide)]
        linarith [hU2 m])
    set X2 := X1.updateRow 2 U2 with hX2
    have e0 (m : Fin 3) : X2 0 m = X 0 m := by
      rw [hX2, updateRow_ne (show (0 : Fin 3) ≠ 2 by decide), hX1,
        updateRow_ne (show (0 : Fin 3) ≠ 1 by decide)]
    have e1 (m : Fin 3) : X2 1 m = U1 m := by
      rw [hX2, updateRow_ne (show (1 : Fin 3) ≠ 2 by decide), hX1, updateRow_self]
    have e2 (m : Fin 3) : X2 2 m = U2 m := by rw [hX2, updateRow_self]
    -- column l minus column j, divided by 3
    have d3 := det_col_op (X := X2) (p := 3) (c := -1) hjl (V := ![k, s1, s2]) (fun m => by
      fin_cases m
      · simp [e0]; linarith
      · simp [e1]; linarith
      · simp [e2]; linarith)
    set X3 := X2.updateCol l ![k, s1, s2] with hX3
    -- column l minus `x k` times column j, divided by 3
    have d4 := det_col_op (X := X3) (p := 3) (c := -(X 0 j * k)) hjl (V := ![-(b * k), w1, w2])
      (fun m => by
        simp only [hX3, updateCol_self, updateCol_ne hjl.symm]
        fin_cases m
        · simp [e0]; linear_combination (-k) * hb
        · simp [e1]; linarith
        · simp [e2]; linarith)
    rw [d1, d2, d3, d4, show ∀ z : ℤ, 3 * (3 * (3 * (3 * z))) = 81 * z from fun z => by ring]
    exact dvd_mul_right _ _
  have c : 3 ∣ X 0 1 - X 0 0 ∨ 3 ∣ X 0 2 - X 0 0 ∨ 3 ∣ X 0 2 - X 0 1 := by
    have := hu 0 0; have := hu 0 1; have := hu 0 2; omega
  rcases c with c | c | c
  · exact core 0 1 (by decide) c
  · exact core 0 2 (by decide) c
  · exact core 1 2 (by decide) c

/-- When all nine roots are prime to 3, `81 ∣ det`. -/
theorem eightyone_dvd_det (h : AdditiveCubes X) (hu : ∀ i j, ¬ 3 ∣ X i j) : 81 ∣ X.det := by
  by_cases hr : 3 ∣ X 1 0 - X 0 0 ∧ 3 ∣ X 2 0 - X 0 0
  · exact eightyone_of_rows h hu hr.1 hr.2
  by_cases hc : 3 ∣ X 0 1 - X 0 0 ∧ 3 ∣ X 0 2 - X 0 0
  · rw [← det_transpose]
    exact eightyone_of_rows h.transpose (fun i j => hu j i) (by simpa using hc.1)
      (by simpa using hc.2)
  exfalso
  rw [not_and_or] at hr hc
  have sq (i j : Fin 3) (hi : ¬ 3 ∣ X i 0 - X 0 0) (hj : ¬ 3 ∣ X 0 j - X 0 0) : False :=
    unit_square (h i j) (hu 0 0) (hu i 0) (hu 0 j) (hu i j) hi hj
  rcases hr with hr | hr <;> rcases hc with hc | hc
  · exact sq 1 1 hr hc
  · exact sq 1 2 hr hc
  · exact sq 2 1 hr hc
  · exact sq 2 2 hr hc

/-- With both divisors: `324 ∣ det` for unit roots. -/
theorem three_hundred_twenty_four_dvd_det (h : AdditiveCubes X) (hu : ∀ i j, ¬ 3 ∣ X i j) :
    324 ∣ X.det := by
  have := four_dvd_det h
  have := eightyone_dvd_det h hu
  omega

/-! ## Sorted root grids -/

theorem additiveCubes_of_sortedRootGrid {g : Grid ℤ} (hg : SortedRootGrid g) :
    AdditiveCubes (Matrix.of g) := fun i j => by
  simpa using hg.2.2.2.2 i j

theorem sortedRootGrid_det {g : Grid ℤ} (hg : SortedRootGrid g) : 36 ∣ (Matrix.of g).det :=
  thirtysix_dvd_det (additiveCubes_of_sortedRootGrid hg)

theorem sortedRootGrid_det_units {g : Grid ℤ} (hg : SortedRootGrid g)
    (hu : ∀ i j, ¬ 3 ∣ g i j) : 324 ∣ (Matrix.of g).det :=
  three_hundred_twenty_four_dvd_det (additiveCubes_of_sortedRootGrid hg) (by simpa using hu)

#print axioms thirtysix_dvd_det
#print axioms eightyone_dvd_det
#print axioms three_hundred_twenty_four_dvd_det
#print axioms sortedRootGrid_det
#print axioms sortedRootGrid_det_units

end OMA.SemiMagicCubes.RootDeterminant

/-! ## Status (2026-11-30)

Checked with the README module recipe for `ResearchClaims RootDeterminantDivisibility`
(Lean 4.33.1, formal-conjectures 9097e2f9, ResearchClaims.lean sha256 63c99e0e…): exit 0 in about
11 s; the axiom reports list only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`,
`native_decide` or new axioms.

Proved, for every integer `3 × 3` array with `x_ij³ + x_00³ = x_i0³ + x_0j³` and the actual
`Matrix.det` (no positivity, ordering or distinctness assumed): `thirtysix_dvd_det`;
`eightyone_dvd_det` when all nine entries are prime to 3, hence `324 ∣ det`; and the same for
`Matrix.of g` with `SortedRootGrid g` (`sortedRootGrid_det`, `sortedRootGrid_det_units`).

Not formalized here: the other statements of `global_descent_determinant.md` (the divisor `M`, the
archimedean bound on `Δ`, `lcm(36, M) ∣ D`, and the local sharpness examples).
-/
