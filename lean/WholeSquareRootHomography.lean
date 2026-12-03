import WholeSquareCollisionProjection

/-! Algebraic and order certificates for WholeSquareRootHomography.md.
Degree bounds and the dominant self-map classification enter in the note. -/

namespace OMA.SemiMagicCubes.WholeSquareRootHomography

def denominator (v r : ℚ) : ℚ := 1 + v * r

def normalizedRoot (v w r : ℚ) : ℚ := 1 + w * (r / denominator v r)

theorem normalized_difference {v w r s : ℚ}
    (hr : denominator v r ≠ 0) (hs : denominator v s ≠ 0) :
    normalizedRoot v w s - normalizedRoot v w r =
      w * (s - r) / (denominator v r * denominator v s) := by
  unfold normalizedRoot
  field_simp [hr, hs]
  unfold denominator
  ring

theorem order_same_side {v w r s : ℚ} (hw : 0 < w) (hrs : r < s)
    (hden : 0 < denominator v r * denominator v s) :
    normalizedRoot v w r < normalizedRoot v w s := by
  have hn := (mul_pos_iff.mp hden)
  have hr : denominator v r ≠ 0 := by
    rcases hn with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.ne'
    · exact h.ne
  have hs : denominator v s ≠ 0 := by
    rcases hn with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.ne'
    · exact h.ne
  apply sub_pos.mp
  rw [normalized_difference hr hs]
  exact div_pos (mul_pos hw (sub_pos.mpr hrs)) hden

theorem order_crosses_pole {v w r s : ℚ} (hw : 0 < w) (hrs : r < s)
    (hden : denominator v r * denominator v s < 0) :
    normalizedRoot v w s < normalizedRoot v w r := by
  have hr : denominator v r ≠ 0 := left_ne_zero_of_mul (ne_of_lt hden)
  have hs : denominator v s ≠ 0 := right_ne_zero_of_mul (ne_of_lt hden)
  apply sub_neg.mp
  rw [normalized_difference hr hs]
  exact div_neg_of_pos_of_neg (mul_pos hw (sub_pos.mpr hrs)) hden

/-- After a positive pivot normalization, the constant term cancels, and
the determinant parameter is a common factor of all four rectangles. -/
theorem normalized_cube_rectangle (w x y z t : ℚ) :
    (1 + w * x)^3 + (1 + w * t)^3 - (1 + w * y)^3 - (1 + w * z)^3 =
      w * (3 * (x + t - y - z) + 3 * w * (x^2 + t^2 - y^2 - z^2) +
        w^2 * (x^3 + t^3 - y^3 - z^3)) := by ring

/-- No positive rectangle of cube values survives inversion in its own
placement. -/
theorem reciprocal_rectangle {u h k : ℚ} (hu : 0 < u) (hh : 0 < h) (hk : 0 < k) :
    0 < 1 / u + 1 / (u + h + k) - 1 / (u + h) - 1 / (u + k) := by
  have he :
      1 / u + 1 / (u + h + k) - 1 / (u + h) - 1 / (u + k) =
        h * k * (2 * u + h + k) / (u * (u + h) * (u + k) * (u + h + k)) := by
    field_simp [hu.ne', (add_pos hu hh).ne', (add_pos hu hk).ne',
      (add_pos (add_pos hu hh) hk).ne']
    ring
  rw [he]
  positivity

/-- A specialisation at a private pole of one rectangle has a pure
quadratic as its cleared equation. The other constant term prevents
a common projective root. -/
theorem private_pole_nonzero {a d e f : ℚ} (ha : a ≠ 0) (hf : f ≠ 0) :
    (a * f - 0 * d)^2 - (a * e - 0 * d) * (0 * f - 0 * e) ≠ 0 := by
  simpa using pow_ne_zero 2 (mul_ne_zero ha hf)

theorem resultant_of_common_parameter {a b c d e f w : ℚ}
    (h₁ : a * w^2 + b * w + c = 0)
    (h₂ : d * w^2 + e * w + f = 0) :
    (a * f - c * d)^2 - (a * e - b * d) * (b * f - c * e) = 0 := by
  apply OMA.SemiMagicCubes.WholeSquareCollisionProjection.common_residual_resultant
    (s := 1) (t := w) (.inl one_ne_zero)
  · simpa using h₁
  · simpa using h₂

/-- The projective test uses three distinct marks of the first rectangle
outside the second one. A quadratic vanishing at all three is zero. -/
theorem nonzero_at_one_of_three {a b c x y z : ℚ}
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a*x^2+b*x+c ≠ 0 ∨ a*y^2+b*y+c ≠ 0 ∨ a*z^2+b*z+c ≠ 0 := by
  by_contra hn
  push Not at hn
  have hy : (x-y) * (a*(x+y)+b) = 0 := by linear_combination hn.1 - hn.2.1
  have hz : (x-z) * (a*(x+z)+b) = 0 := by linear_combination hn.1 - hn.2.2
  have hy' := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hxy)
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxz)
  have ha : a * (y-z) = 0 := by linear_combination hy' - hz'
  have ha' := (mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hyz)
  simp [ha'] at hy'
  exact hne.elim (fun h => h ha') (fun h => h.elim (fun h => h hy')
    (fun h => h (by simpa [ha', hy'] using hn.1)))

/-- An irredundant additive layout has the same relative row order in
every column and the same column order in every row. -/
theorem additive_layout_order {ι κ : Type*} (x : ι → κ → ℚ) (a : ι → ℚ) (b : κ → ℚ)
    (h : ∀ i j, x i j ^ 3 = a i + b j) :
    (∀ i k j, x i j < x k j ↔ a i < a k) ∧
      (∀ j l i, x i j < x i l ↔ b j < b l) := by
  have hm := Odd.strictMono_pow (R := ℚ) (by decide : Odd (3 : ℕ))
  constructor
  · intro i k j
    rw [← hm.lt_iff_lt, h, h]
    exact add_lt_add_iff_right _
  · intro j l i
    rw [← hm.lt_iff_lt, h, h]
    exact add_lt_add_iff_left _

/-- Two distinct zeros of the curvature polynomial in a single positive
branch force the pole to lie above the zero of the homography. -/
theorem two_curvatures_one_branch {p q x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (h₁ : 2*x^2 - 3*q*x + p*q = 0) (h₂ : 2*y^2 - 3*q*y + p*q = 0)
    (hpq : p ≠ q) (hside : p ≤ x ∨ y ≤ p) :
    0 < q ∧ q < p ∧ 8*p < 9*q ∧ y < q := by
  have hsum' : (y-x)*(2*(x+y)-3*q)=0 := by linear_combination h₂ - h₁
  have hsum := (mul_eq_zero.mp hsum').resolve_left (sub_ne_zero.mpr hxy.ne')
  have hprod : p*q = 2*x*y := by linear_combination h₁ - x * hsum
  have hq : 0 < q := by linarith
  have hy : 0 < y := hx.trans hxy
  have hprodpos : 0 < p*q := by rw [hprod]; positivity
  have hp := pos_of_mul_pos_left hprodpos hq.le
  have hfac (z : ℝ) :
      2*z^2 - 3*q*z + p*q = 2*(z-x)*(z-y) := by
    linear_combination z*hsum + hprod
  have hqp : q < p := by
    by_contra hn
    have hpq' : p < q := lt_of_le_of_ne (le_of_not_gt hn) hpq
    have hneg : 2*(p-x)*(p-y) < 0 := by
      have hh := mul_neg_of_pos_of_neg hp (sub_neg.mpr hpq')
      linarith [hfac p]
    rcases hside with hs | hs
    · have hnn := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs)
        (sub_nonpos.mpr (hs.trans hxy.le))
      nlinarith
    · have hnn := mul_nonneg (sub_nonneg.mpr (hxy.le.trans hs)) (sub_nonneg.mpr hs)
      nlinarith
  have hwidth : 0 < 9*q-8*p := by
    have hs : 0 < (y-x)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne')
    have hdis : q*(9*q-8*p) = 4*(y-x)^2 := by
      linear_combination -(2*(x+y)+3*q)*hsum - 8*hprod
    have hpos : 0 < q*(9*q-8*p) := by rw [hdis]; positivity
    exact pos_of_mul_pos_right hpos hq.le
  have hyq : y < q := by
    by_contra hn
    have hy' := le_of_not_gt hn
    have hxq : x < q := by linarith
    have hn' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxq.le) (sub_nonpos.mpr hy')
    have hp' := mul_pos hq (sub_pos.mpr hqp)
    nlinarith [hfac q]
  exact ⟨hq, hqp, by linarith, hyq⟩

/-- A fixed positive cube increment cannot give the same transformed
increment at two starts when the transformed derivative is strictly monotone. -/
theorem no_rectangle_of_strict_derivative (F F' : ℝ → ℝ)
    {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hd : ∀ x ∈ Set.Icc a (b+h), HasDerivAt F (F' x) x)
    (hm : StrictMonoOn F' (Set.Icc a (b+h)) ∨ StrictAntiOn F' (Set.Icc a (b+h))) :
    F (a+h) - F a ≠ F (b+h) - F b := by
  intro heq
  let G x := F (x+h) - F x
  have hG (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt G (F' (x+h) - F' x) x := by
    have hfirst : x+h ∈ Set.Icc a (b+h) :=
      ⟨hx.1.trans (le_add_of_nonneg_right hh.le), by linarith [hx.2]⟩
    have hsecond : x ∈ Set.Icc a (b+h) :=
      ⟨hx.1, hx.2.trans (le_add_of_nonneg_right hh.le)⟩
    have hcomp := (hd _ hfirst).comp x ((hasDerivAt_id x).add_const h)
    have hdiff := hcomp.sub (hd _ hsecond)
    change HasDerivAt G (F' (x+h) * 1 - F' x) x at hdiff
    simpa only [mul_one] using hdiff
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero hab
    (fun x hx ↦ (hG x hx).continuousAt.continuousWithinAt) heq
    (fun x hx ↦ hG x (Set.Ioo_subset_Icc_self hx))
  have hfirst : z+h ∈ Set.Icc a (b+h) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsecond : z ∈ Set.Icc a (b+h) := ⟨hz.1.le, by linarith [hz.2]⟩
  have hlt : z < z+h := by linarith
  rcases hm with hm | hm
  · exact (hm hsecond hfirst hlt).ne (sub_eq_zero.mp hz').symm
  · exact (hm hsecond hfirst hlt).ne (sub_eq_zero.mp hz')

theorem fixed_denominator_affine {u v z : ℚ} (hu : u ≠ 0) :
    1 + v*z = (v/u) * (1 + u*z) + (1 - v/u) := by
  field_simp [hu]
  ring

def crossRatio (a b c d : ℚ) : ℚ := (c-a)*(d-b)/((d-a)*(c-b))

theorem cross_ratio_preserved {v w a b c d : ℚ} (hw : w ≠ 0)
    (ha : denominator v a ≠ 0) (hb : denominator v b ≠ 0)
    (hc : denominator v c ≠ 0) (hd : denominator v d ≠ 0)
    (hda : d ≠ a) (hcb : c ≠ b) :
    crossRatio (normalizedRoot v w a) (normalizedRoot v w b)
      (normalizedRoot v w c) (normalizedRoot v w d) = crossRatio a b c d := by
  unfold crossRatio
  rw [normalized_difference ha hc, normalized_difference hb hd,
    normalized_difference ha hd, normalized_difference hb hc]
  field_simp [hw, ha, hb, hc, hd, sub_ne_zero.mpr hda, sub_ne_zero.mpr hcb]

/-- Every raw numerator and denominator of a four-root cross-ratio is
bounded by the square of the integral root spread. -/
theorem gap_product_bound {Z a b c d : ℤ}
    (ha : 1 ≤ a ∧ a ≤ Z) (hb : 1 ≤ b ∧ b ≤ Z)
    (hc : 1 ≤ c ∧ c ≤ Z) (hd : 1 ≤ d ∧ d ≤ Z) :
    |(a-b)*(c-d)| ≤ (Z-1)^2 := by
  have h₁ : |a-b| ≤ Z-1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have h₂ : |c-d| ≤ Z-1 := abs_le.mpr ⟨by linarith [hc.1, hd.2], by linarith [hc.2, hd.1]⟩
  simpa [abs_mul, pow_two] using mul_le_mul h₁ h₂ (abs_nonneg _) (by linarith [ha.1, ha.2])

#print axioms normalized_difference
#print axioms order_same_side
#print axioms order_crosses_pole
#print axioms normalized_cube_rectangle
#print axioms reciprocal_rectangle
#print axioms private_pole_nonzero
#print axioms resultant_of_common_parameter
#print axioms nonzero_at_one_of_three
#print axioms additive_layout_order
#print axioms two_curvatures_one_branch
#print axioms no_rectangle_of_strict_derivative
#print axioms fixed_denominator_affine
#print axioms cross_ratio_preserved
#print axioms gap_product_bound

end OMA.SemiMagicCubes.WholeSquareRootHomography
