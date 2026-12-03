import TwistedCubicProp4Solutions

/-!
# Proposition 4: the rows of pattern 131 and the third-column step of Corollary 5

* `rows_from_W`: the Lean rows are exactly the note's construction for pattern `131`:
  `x_m = Re F_m + √3 Im F_m`, `y_m = Re F_m - √3 Im F_m`, where `F_m` is the monic cubic with
  roots `T_m¹`, i.e. `F₀ = (t - w̄₁)(t - w₂)(t - v)`, `F₁ = (t - w₀)(t - w₂)(t - v̄)`, and
  `w₀ = i`, `w₁ = x + (5+√13)/6 i`, `w₂ = 2x + i`, `v = x + (1+√13)/6 i`, `x² = (1+√13)/2`,
  `x > 0`.
* `prop4`: for each of the four sign choices of the certificate script (row `(x, y) ↦ (-y, -x)`),
  the real solutions of `X³ - Y³ = Δ` with `deg X, deg Y ≤ 3` are the two columns and their
  images `(-Y, -X)`.
* `third_column`: with any global real scalar, a third column that is positive at a point where
  both row-0 entries are positive repeats one of the two columns.
-/

namespace OMA.SemiMagicCubes.TwistedCubicProp4

open Polynomial OMA.SemiMagicCubes.TwistedCubicIntervals ComplexConjugate

/-! ### The rows of pattern `131` -/

set_option linter.unusedSimpArgs false

noncomputable def w0c : ℂ := ⟨0, 1⟩
noncomputable def w1c : ℂ := ⟨xv, (5 + Real.sqrt 13) / 6⟩
noncomputable def w2c : ℂ := ⟨2 * xv, 1⟩
noncomputable def vc : ℂ := ⟨xv, (1 + Real.sqrt 13) / 6⟩

theorem xv_pos : 0 < xv := Real.sqrt_pos.mpr (by positivity)

theorem xv_sq : xv ^ 2 = (1 + Real.sqrt 13) / 2 := Real.sq_sqrt (by positivity)

theorem s13_eq : Real.sqrt 13 = 2 * xv ^ 2 - 1 := by rw [xv_sq]; ring

theorem x0_W0 : kv (kx0.getD 0 []) = (f1R ((starRingEnd ℂ) w1c) w2c (vc) 0).re + (rv) * (f1R ((starRingEnd ℂ) w1c) w2c (vc) 0).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, kx0, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination ((1 / 9 : ℝ) * rv + (2 / 9 : ℝ) * xv) * hx + (0) * hr

theorem x0_W1 : kv (kx0.getD 1 []) = (f1R ((starRingEnd ℂ) w1c) w2c (vc) 1).re + (rv) * (f1R ((starRingEnd ℂ) w1c) w2c (vc) 1).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, kx0, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination ((-1 / 9 : ℝ)) * hx + (0) * hr

theorem x0_W2 : kv (kx0.getD 2 []) = (f1R ((starRingEnd ℂ) w1c) w2c (vc) 2).re + (rv) * (f1R ((starRingEnd ℂ) w1c) w2c (vc) 2).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, kx0, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

theorem y0_W0 : kv (ky0.getD 0 []) = (f1R ((starRingEnd ℂ) w1c) w2c (vc) 0).re + (-rv) * (f1R ((starRingEnd ℂ) w1c) w2c (vc) 0).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, ky0, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination ((-1 / 9 : ℝ) * rv + (2 / 9 : ℝ) * xv) * hx + (0) * hr

theorem y0_W1 : kv (ky0.getD 1 []) = (f1R ((starRingEnd ℂ) w1c) w2c (vc) 1).re + (-rv) * (f1R ((starRingEnd ℂ) w1c) w2c (vc) 1).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, ky0, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination ((-1 / 9 : ℝ)) * hx + (0) * hr

theorem y0_W2 : kv (ky0.getD 2 []) = (f1R ((starRingEnd ℂ) w1c) w2c (vc) 2).re + (-rv) * (f1R ((starRingEnd ℂ) w1c) w2c (vc) 2).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, ky0, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

theorem x1_W0 : kv (kx1.getD 0 []) = (f1R (w0c) w2c ((starRingEnd ℂ) vc) 0).re + (rv) * (f1R (w0c) w2c ((starRingEnd ℂ) vc) 0).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, kx1, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

theorem x1_W1 : kv (kx1.getD 1 []) = (f1R (w0c) w2c ((starRingEnd ℂ) vc) 1).re + (rv) * (f1R (w0c) w2c ((starRingEnd ℂ) vc) 1).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, kx1, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

theorem x1_W2 : kv (kx1.getD 2 []) = (f1R (w0c) w2c ((starRingEnd ℂ) vc) 2).re + (rv) * (f1R (w0c) w2c ((starRingEnd ℂ) vc) 2).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, kx1, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

theorem y1_W0 : kv (ky1.getD 0 []) = (f1R (w0c) w2c ((starRingEnd ℂ) vc) 0).re + (-rv) * (f1R (w0c) w2c ((starRingEnd ℂ) vc) 0).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, ky1, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

theorem y1_W1 : kv (ky1.getD 1 []) = (f1R (w0c) w2c ((starRingEnd ℂ) vc) 1).re + (-rv) * (f1R (w0c) w2c ((starRingEnd ℂ) vc) 1).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, ky1, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

theorem y1_W2 : kv (ky1.getD 2 []) = (f1R (w0c) w2c ((starRingEnd ℂ) vc) 2).re + (-rv) * (f1R (w0c) w2c ((starRingEnd ℂ) vc) 2).im := by
  have hx := xv_four
  have hr := rv_sq
  simp only [kv, Kel.val, ky1, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, f1R, w0c, w1c, w2c, vc, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, s13_eq]
  push_cast
  linear_combination (0) * hx + (0) * hr

/-- A monic cubic whose three lower coefficients are `Re + s Im` of those of a complex cubic. -/
theorem row_W {l : List Kel} {a b c : ℂ} {s : ℝ}
    (h0 : kv (l.getD 0 []) = (f1R a b c 0).re + s * (f1R a b c 0).im)
    (h1 : kv (l.getD 1 []) = (f1R a b c 1).re + s * (f1R a b c 1).im)
    (h2 : kv (l.getD 2 []) = (f1R a b c 2).re + s * (f1R a b c 2).im) (k : ℕ) :
    (cubR l).coeff k = (((X - C a) * (X - C b) * (X - C c)).coeff k).re +
      s * (((X - C a) * (X - C b) * (X - C c)).coeff k).im := by
  have key : ∀ m : Fin 4, (cubR l).coeff m = (f1R a b c m).re + s * (f1R a b c m).im := by
    intro m
    fin_cases m
    · exact (show (cubR l).coeff 0 = kv (l.getD 0 []) by
        simp [cubR, coeff_X, coeff_C, coeff_X_pow]).trans h0
    · exact (show (cubR l).coeff 1 = kv (l.getD 1 []) by
        simp [cubR, coeff_X, coeff_C, coeff_X_pow]).trans h1
    · exact (show (cubR l).coeff 2 = kv (l.getD 2 []) by
        simp [cubR, coeff_X, coeff_C, coeff_X_pow]).trans h2
    · exact (show (cubR l).coeff 3 = (f1R a b c 3).re + s * (f1R a b c 3).im by
        rw [cubR_coeff3]; simp [f1R])
  rcases lt_or_ge k 4 with hk | hk
  · have e := key ⟨k, hk⟩
    rw [← coeff_cubic a b c] at e
    exact e
  · have d1 : (cubR l).natDegree < k := by rw [cubR_natDegree]; omega
    have d2 : ((X - C a) * (X - C b) * (X - C c)).natDegree < k := by
      rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
        natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
        natDegree_X_sub_C, natDegree_X_sub_C]
      omega
    rw [coeff_eq_zero_of_natDegree_lt d1, coeff_eq_zero_of_natDegree_lt d2]
    simp

/-- `F₀`, the monic cubic with roots `T₀¹ = {w̄₁, w₂, v}`. -/
noncomputable def F0W : ℂ[X] := (X - C (conj w1c)) * (X - C w2c) * (X - C vc)

/-- `F₁`, the monic cubic with roots `T₁¹ = {w₀, w₂, v̄}`. -/
noncomputable def F1W : ℂ[X] := (X - C w0c) * (X - C w2c) * (X - C (conj vc))

/-- **The rows are the note's rows for pattern `131`:** `x_m = Re F_m + √3 Im F_m` and
`y_m = Re F_m - √3 Im F_m`, coefficientwise. -/
theorem rows_from_W (k : ℕ) :
    x0.coeff k = (F0W.coeff k).re + rv * (F0W.coeff k).im ∧
    y0.coeff k = (F0W.coeff k).re - rv * (F0W.coeff k).im ∧
    x1.coeff k = (F1W.coeff k).re + rv * (F1W.coeff k).im ∧
    y1.coeff k = (F1W.coeff k).re - rv * (F1W.coeff k).im := by
  refine ⟨row_W x0_W0 x0_W1 x0_W2 k, ?_, row_W x1_W0 x1_W1 x1_W2 k, ?_⟩
  · rw [y0, F0W, row_W y0_W0 y0_W1 y0_W2 k]; ring
  · rw [y1, F1W, row_W y1_W0 y1_W1 y1_W2 k]; ring

/-! ### All four sign choices -/

/-- **Proposition 4.** For each sign choice `(f₀, f₁)` of the certificate script, with rows
`(a, b) = rowX f₀ (x₀, y₀)` and `(a', b') = rowX f₁ (x₁, y₁)`, the real solutions of
`X³ - Y³ = a³ - k₁a'³` with `deg X, deg Y ≤ 3` are exactly the columns `(a, c a')`, `(b, c b')`
and their images `(-c a', -a)`, `(-c b', -b)`, where `c = k₁^{1/3}`. -/
theorem prop4 (f0 f1 : Bool) {X Y : ℝ[X]} (hX : X.natDegree ≤ 3) (hY : Y.natDegree ≤ 3)
    (h : X ^ 3 - Y ^ 3 = deltaF f0 f1) :
    (X, Y) = (rowX f0 x0 y0, C cr * rowX f1 x1 y1) ∨
      (X, Y) = (rowX f0 y0 x0, C cr * rowX f1 y1 x1) ∨
      (X, Y) = (-(C cr * rowX f1 x1 y1), -rowX f0 x0 y0) ∨
      (X, Y) = (-(C cr * rowX f1 y1 x1), -rowX f0 y0 x0) := by
  obtain ⟨eA, eB, eB', eA'⟩ := deltaF_eq
  cases f0 <;> cases f1
  · rw [eA] at h
    rcases prop4A hX hY h with e | e | e | e <;> simp only [Prod.mk.injEq] at e <;>
      obtain ⟨rfl, rfl⟩ := e <;> simp [rowX]
  · rw [eB] at h
    rcases prop4B hX hY h with e | e | e | e <;> simp only [Prod.mk.injEq] at e <;>
      obtain ⟨rfl, rfl⟩ := e <;> simp [rowX]
  · rw [eB'] at h
    rcases prop4B_neg hX hY h with e | e | e | e <;> simp only [Prod.mk.injEq] at e <;>
      obtain ⟨rfl, rfl⟩ := e <;> simp [rowX]
  · rw [eA'] at h
    rcases prop4A_neg hX hY h with e | e | e | e <;> simp only [Prod.mk.injEq] at e <;>
      obtain ⟨rfl, rfl⟩ := e <;> simp [rowX]

/-- **The third-column step of Corollary 5.** Take the grid rows `g (a, b)` and `g c (a', b')`
for a sign choice and a global real scalar `g ≠ 0`. A pair `(X, Y)` of real polynomials of degree
at most three with `X³ - Y³ = g³ (a³ - k₁a'³)` (the rectangle condition with column 0) whose
row-1 entry is positive at a point `t` where both row-0 entries are positive is one of the two
columns. -/
theorem third_column (f0 f1 : Bool) {g : ℝ} (hg : g ≠ 0) {X Y : ℝ[X]} (hX : X.natDegree ≤ 3)
    (hY : Y.natDegree ≤ 3) (h : X ^ 3 - Y ^ 3 = C (g ^ 3) * deltaF f0 f1) {t : ℝ}
    (ha : 0 < (C g * rowX f0 x0 y0).eval t) (hb : 0 < (C g * rowX f0 y0 x0).eval t)
    (hY0 : 0 < Y.eval t) :
    (X, Y) = (C g * rowX f0 x0 y0, C g * (C cr * rowX f1 x1 y1)) ∨
      (X, Y) = (C g * rowX f0 y0 x0, C g * (C cr * rowX f1 y1 x1)) := by
  have hX' : (C g⁻¹ * X).natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans hX
  have hY' : (C g⁻¹ * Y).natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans hY
  have hgg : (C g⁻¹) ^ 3 * C (g ^ 3) = (1 : ℝ[X]) := by
    rw [← C_pow, ← C_mul, ← mul_pow, inv_mul_cancel₀ hg, one_pow, C_1]
  have h' : (C g⁻¹ * X) ^ 3 - (C g⁻¹ * Y) ^ 3 = deltaF f0 f1 := by
    linear_combination (C g⁻¹) ^ 3 * h + deltaF f0 f1 * hgg
  have back : ∀ Z : ℝ[X], Z = C g * (C g⁻¹ * Z) := fun Z => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hg, C_1, one_mul]
  rcases prop4 f0 f1 hX' hY' h' with e | e | e | e <;> simp only [Prod.mk.injEq] at e
  · left; rw [back X, back Y, e.1, e.2]
  · right; rw [back X, back Y, e.1, e.2]
  · exfalso
    rw [back Y, e.2] at hY0
    simp only [eval_mul, eval_C, eval_neg, mul_neg] at hY0 ha
    linarith
  · exfalso
    rw [back Y, e.2] at hY0
    simp only [eval_mul, eval_C, eval_neg, mul_neg] at hY0 hb
    linarith

end OMA.SemiMagicCubes.TwistedCubicProp4

open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms rows_from_W
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms prop4
open OMA.SemiMagicCubes.TwistedCubicProp4 in
#print axioms third_column
