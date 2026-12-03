import Mathlib

/-!
# Positive unbounded points on the ratio conic

Fix a rational ratio `q > 1`. A rational point of the conic `3 (U² - q V²) = q³ - 1` gives the
cube-difference equation `(x+1)³ - x³ = (y+q)³ - y³` through `x = (U-1)/2`, `y = (V-q)/2`.

The norm-one transform `U' = ((q+1) U + 2 q V)/(q-1)`, `V' = (2 U + (q+1) V)/(q-1)` preserves
`U² - q V²`, satisfies `U' - V' = U + V` and raises `V` by `2 (U+V)/(q-1)`. Starting from a point
with nonnegative coordinates, iterating it makes both `V` and `U - V` exceed any bound, so the
roots become positive and sorted (`ratio_positive_lifts`). Clearing denominators yields four
distinct positive integers `a < b < c < d` with `a³ + d³ = b³ + c³` and `b - a = q (d - c)`
(`integral_rectangle`).
-/

namespace OMA.SemiMagicCubes.RatioPositiveLifts

/-- One application of the norm-one transform to a point with nonnegative coordinates. -/
theorem step {q U V : ℚ} (hq : 1 < q) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ U' V' : ℚ, U' ^ 2 - q * V' ^ 2 = U ^ 2 - q * V ^ 2 ∧ 0 ≤ U' ∧ 0 ≤ V' ∧
      U' - V' = U + V ∧ V' = V + 2 * (U + V) / (q - 1) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  refine ⟨((q + 1) * U + 2 * q * V) / (q - 1), (2 * U + (q + 1) * V) / (q - 1),
    ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · exact div_nonneg (by nlinarith) hq1.le
  · exact div_nonneg (by nlinarith) hq1.le
  · field_simp
    ring
  · field_simp
    ring

/-- Points of the conic with nonnegative coordinates, `U + V` at least `s`, and `V` at least
`n` fixed increments. -/
theorem iterate {q s : ℚ} (hq : 1 < q) {U₀ V₀ : ℚ}
    (hconic : 3 * (U₀ ^ 2 - q * V₀ ^ 2) = q ^ 3 - 1) (hU : 0 ≤ U₀) (hV : 0 ≤ V₀)
    (hs : s ≤ U₀ + V₀) (n : ℕ) :
    ∃ U V : ℚ, 3 * (U ^ 2 - q * V ^ 2) = q ^ 3 - 1 ∧ 0 ≤ U ∧ 0 ≤ V ∧ s ≤ U + V ∧
      n * (2 * s / (q - 1)) ≤ V := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  induction n with
  | zero =>
    refine ⟨U₀, V₀, hconic, hU, hV, hs, ?_⟩
    simpa using hV
  | succ n ih =>
    obtain ⟨U, V, hc, hU, hV, hs, hn⟩ := ih
    obtain ⟨U', V', hc', hU', hV', hdiff, hV'eq⟩ := step hq hU hV
    have hinc : 2 * s / (q - 1) ≤ 2 * (U + V) / (q - 1) := by gcongr
    refine ⟨U', V', by rw [hc']; exact hc, hU', hV', by linarith, ?_⟩
    push_cast
    linarith

/-- On the ratio conic with `q > 1`, the cube-difference equation has rational solutions with
`0 < y < y + q < x` and `y` above any given bound. -/
theorem ratio_positive_lifts {q : ℚ} (hq : 1 < q)
    (hconic : ∃ U V : ℚ, 3 * (U ^ 2 - q * V ^ 2) = q ^ 3 - 1) (B : ℚ) (hB : 0 ≤ B) :
    ∃ x y : ℚ, B < y ∧ 0 < y ∧ y + q < x ∧
      (x + 1) ^ 3 - x ^ 3 = (y + q) ^ 3 - y ^ 3 := by
  obtain ⟨U, V, h⟩ := hconic
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have habs : 3 * (|U| ^ 2 - q * |V| ^ 2) = q ^ 3 - 1 := by rwa [sq_abs, sq_abs]
  -- `U = 0` would make the left side nonpositive while `q³ - 1 > 0`.
  have hU0 : 0 < |U| := by
    refine abs_pos.mpr fun hU => ?_
    subst hU
    have : 0 ≤ q * V ^ 2 := mul_nonneg (by linarith) (sq_nonneg V)
    have : 1 < q ^ 3 := one_lt_pow₀ hq (by norm_num)
    linarith
  set s := |U| + |V| with hs_def
  have hs : 0 < s := by positivity
  have hd : 0 < 2 * s / (q - 1) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * B + 2 * q + 1) / (2 * s / (q - 1)))
  have hT : 2 * B + 2 * q + 1 < n * (2 * s / (q - 1)) := (div_lt_iff₀ hd).mp hn
  obtain ⟨U₁, V₁, hc₁, hU₁, hV₁, -, hn₁⟩ :=
    iterate hq habs (abs_nonneg U) (abs_nonneg V) le_rfl n
  obtain ⟨U₂, V₂, hc₂, -, -, hdiff, hV₂⟩ := step hq hU₁ hV₁
  have hgrow : 0 ≤ 2 * (U₁ + V₁) / (q - 1) := by positivity
  refine ⟨(U₂ - 1) / 2, (V₂ - q) / 2, by linarith, by linarith, by linarith, ?_⟩
  linear_combination (1 / 4 : ℚ) * hc₁ + (3 / 4 : ℚ) * hc₂

/-- Clearing the denominators of a sorted positive solution gives four distinct positive
integers in a cube rectangle whose two increments have ratio `q`. -/
theorem integral_of_rational {q x y : ℚ} (hy : 0 < y) (hyx : y + q < x) (hq : 0 < q)
    (h : (x + 1) ^ 3 - x ^ 3 = (y + q) ^ 3 - y ^ 3) :
    ∃ a b c d : ℤ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3 ∧
      ((b - a : ℤ) : ℚ) = q * ((d - c : ℤ) : ℚ) := by
  set L : ℤ := x.den * y.den * q.den with hL_def
  have hL : (0 : ℚ) < L := by rw [hL_def]; push_cast; positivity
  have hx : ((x.num * y.den * q.den : ℤ) : ℚ) = L * x := by
    rw [hL_def]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hy' : ((y.num * x.den * q.den : ℤ) : ℚ) = L * y := by
    rw [hL_def]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have hq' : ((q.num * x.den * y.den : ℤ) : ℚ) = L * q := by
    rw [hL_def]; push_cast; rw [← Rat.mul_den_eq_num q]; ring
  refine ⟨y.num * x.den * q.den, y.num * x.den * q.den + q.num * x.den * y.den,
    x.num * y.den * q.den, x.num * y.den * q.den + L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℚ) < ((y.num * x.den * q.den : ℤ) : ℚ) by
      rw [hy']; positivity)
  · exact_mod_cast (show ((y.num * x.den * q.den : ℤ) : ℚ) <
        ((y.num * x.den * q.den + q.num * x.den * y.den : ℤ) : ℚ) by
      push_cast at hy' hq' ⊢; rw [hy', hq']; nlinarith)
  · exact_mod_cast (show ((y.num * x.den * q.den + q.num * x.den * y.den : ℤ) : ℚ) <
        ((x.num * y.den * q.den : ℤ) : ℚ) by
      push_cast at hx hy' hq' ⊢; rw [hx, hy', hq']; nlinarith)
  · exact_mod_cast (show ((x.num * y.den * q.den : ℤ) : ℚ) <
        ((x.num * y.den * q.den + L : ℤ) : ℚ) by push_cast; linarith)
  · apply Int.cast_injective (α := ℚ)
    push_cast at hx hy' hq' ⊢
    rw [hx, hy', hq']
    linear_combination (L : ℚ) ^ 3 * h
  · push_cast at hy' hq' ⊢
    rw [hq']
    ring

/-- On the ratio conic with `q > 1` there is a cube rectangle of four distinct positive
integers `a < b < c < d`, `a³ + d³ = b³ + c³`, with increments in ratio `b - a = q (d - c)`. -/
theorem integral_rectangle {q : ℚ} (hq : 1 < q)
    (hconic : ∃ U V : ℚ, 3 * (U ^ 2 - q * V ^ 2) = q ^ 3 - 1) :
    ∃ a b c d : ℤ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3 ∧
      ((b - a : ℤ) : ℚ) = q * ((d - c : ℤ) : ℚ) := by
  obtain ⟨x, y, -, hy, hyx, h⟩ := ratio_positive_lifts hq hconic 0 le_rfl
  exact integral_of_rational hy hyx (by linarith) h

end OMA.SemiMagicCubes.RatioPositiveLifts

#print axioms OMA.SemiMagicCubes.RatioPositiveLifts.step
#print axioms OMA.SemiMagicCubes.RatioPositiveLifts.iterate
#print axioms OMA.SemiMagicCubes.RatioPositiveLifts.ratio_positive_lifts
#print axioms OMA.SemiMagicCubes.RatioPositiveLifts.integral_of_rational
#print axioms OMA.SemiMagicCubes.RatioPositiveLifts.integral_rectangle
