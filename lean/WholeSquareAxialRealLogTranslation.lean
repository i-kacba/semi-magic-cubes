import WholeSquareAxialLogDeterminantExampleCurve
import ExclusiveDiagonalReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The invariant differential on the actual real group in the global affine
ordinate chart for the negative constant term. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialRealLogTranslation

open Set Filter MeasureTheory WeierstrassCurve
open scoped Topology
open WholeSquareAxialLogDeterminantExampleCurve (realModel RealPoint realMark)
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₃ curve_a₄)
open ExclusiveDiagonalReduction (addX_c addY_c negY_c eqn_c equation_c)

noncomputable section

/-- The unique real abscissa at ordinate `t` on the negative twist. -/
def abscissa (d t : ℝ) : ℝ := (t^2 + 432*d^2)^(1/3:ℝ)

private theorem abscissa_pos {d : ℝ} (hd : d ≠ 0) (t : ℝ) : 0 < abscissa d t :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem abscissa_cube (d t : ℝ) : abscissa d t ^ 3 = t^2 + 432*d^2 := by
  unfold abscissa
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ t^2 + 432*d^2)]
  norm_num

private theorem abscissa_unique {d x t : ℝ} (h : x^3 = t^2+432*d^2) : x = abscissa d t := by
  exact (Odd.pow_injective (show Odd (3:ℕ) by decide)) (h.trans (abscissa_cube d t).symm)

private theorem realModel_eq_curve (d : ℝ) : realModel d = curve (-432*d^2) := rfl

private theorem affine_eqn {d x t : ℝ} (h : (realModel d).toAffine.Nonsingular x t) :
    x^3 = t^2+432*d^2 := by
  have H := h.1
  rw [realModel_eq_curve] at H
  linarith only [eqn_c H]

/-- Every finite ordinate gives an actual nonsingular real point. -/
private theorem ordinate_nonsingular {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    (realModel d).toAffine.Nonsingular (abscissa d t) t := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero (show (realModel d).Δ ≠ 0 by
    simp [realModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hd])).mp
  rw [realModel_eq_curve]
  apply equation_c
  linarith only [abscissa_cube d t]

/-- Every finite ordinate gives an actual nonsingular real point. -/
def ordinatePoint {d : ℝ} (hd : d ≠ 0) (t : ℝ) : RealPoint d :=
  .some _ _ (ordinate_nonsingular hd t)

/-- Invariant differential in ordinate coordinates, with positive orientation. -/
def density (d t : ℝ) : ℝ := 1/(3*abscissa d t^2)

private theorem hasDerivAt_abscissa {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    HasDerivAt (abscissa d) (2*t/(3*abscissa d t^2)) t := by
  have H : HasDerivAt (fun z : ℝ => z^2+432*d^2) (2*t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const (432*d^2)
  have hp : 0 < t^2+432*d^2 := by positivity
  have HD := H.rpow_const (p := (1/3:ℝ)) (Or.inl hp.ne')
  change HasDerivAt (abscissa d) _ t at HD
  refine HD.congr_deriv ?_
  have hr : abscissa d t ^ 2 = (t^2+432*d^2)^(2/3:ℝ) := by
    unfold abscissa
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    norm_num
  rw [hr, show (1/3:ℝ)-1 = -(2/3) by norm_num, Real.rpow_neg hp.le]
  ring

/-- A single slope formula on the secant and tangent charts. The excluded
ordinate is exactly the point opposite the fixed summand. -/
def slope (d b t : ℝ) : ℝ :=
  (abscissa d t^2 + abscissa d b*abscissa d t + abscissa d b^2)/(t+b)

def translatedX (d b t : ℝ) : ℝ := (slope d b t)^2-abscissa d b-abscissa d t

def translatedY (d b t : ℝ) : ℝ :=
  -(slope d b t * (translatedX d b t-abscissa d b) + b)

private theorem slope_mul_x {d b t : ℝ} (ht : t ≠ -b) :
    slope d b t * (abscissa d t-abscissa d b) = t-b := by
  have hs : t+b ≠ 0 := by intro h; apply ht; linarith
  unfold slope
  field_simp
  linear_combination abscissa_cube d t - abscissa_cube d b

private theorem actual_slope {d b t : ℝ} (ht : t ≠ -b) :
    (realModel d).toAffine.slope (abscissa d b) (abscissa d t) b t = slope d b t := by
  rw [realModel_eq_curve]
  by_cases hx : abscissa d b = abscissa d t
  · have H := slope_mul_x (d := d) ht
    rw [hx, sub_self, mul_zero] at H
    have Hbt : b = t := (sub_eq_zero.mp H.symm).symm
    rw [Affine.slope_of_Y_ne hx (by
      rw [negY_c]
      intro h
      exact ht (by linarith)), negY_c]
    subst t
    simp only [slope, curve_a₁, curve_a₂, curve_a₄, zero_mul, mul_zero, add_zero, sub_zero]
    congr 1 <;> ring
  · rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    linear_combination slope_mul_x (d := d) ht

/-- The translated ordinate formula is for the Mathlib addition, including
the nonvertical tangent. -/
theorem add_ordinatePoint {d : ℝ} (hd : d ≠ 0) {b t : ℝ} (ht : t ≠ -b) :
    ordinatePoint hd b + ordinatePoint hd t = ordinatePoint hd (translatedY d b t) := by
  have hy : b ≠ (realModel d).toAffine.negY (abscissa d t) t := by
    rw [realModel_eq_curve, negY_c]
    intro h
    exact ht (by linarith)
  unfold ordinatePoint
  rw [Affine.Point.add_of_Y_ne hy]
  have hx : (realModel d).toAffine.addX (abscissa d b) (abscissa d t)
      ((realModel d).toAffine.slope (abscissa d b) (abscissa d t) b t) = translatedX d b t := by
    rw [actual_slope ht, realModel_eq_curve, addX_c]
    rfl
  have hy' : (realModel d).toAffine.addY (abscissa d b) (abscissa d t) b
      ((realModel d).toAffine.slope (abscissa d b) (abscissa d t) b t) = translatedY d b t := by
    rw [actual_slope ht, realModel_eq_curve, addY_c]
    rfl
  have eqn := affine_eqn (Affine.nonsingular_add
    (ordinate_nonsingular hd b) (ordinate_nonsingular hd t)
    (fun h => hy h.2))
  rw [hx, hy'] at eqn
  rw [Affine.Point.some.injEq]
  exact ⟨hx.trans (abscissa_unique eqn), hy'⟩

private theorem translatedX_eq {d : ℝ} (hd : d ≠ 0) {b t : ℝ} (ht : t ≠ -b) :
    translatedX d b t = abscissa d (translatedY d b t) := by
  have hy : b ≠ (realModel d).toAffine.negY (abscissa d t) t := by
    rw [realModel_eq_curve, negY_c]
    intro h
    exact ht (by linarith)
  have h := add_ordinatePoint hd ht
  unfold ordinatePoint at h
  rw [Affine.Point.add_of_Y_ne hy, Affine.Point.some.injEq] at h
  rw [actual_slope ht] at h
  simpa only [realModel_eq_curve, addX_c, translatedX] using h.1

private theorem slope_identity {d b t : ℝ} (ht : t ≠ -b) :
    (t+b)*(abscissa d t-translatedX d b t) =
      2*t*(2*abscissa d t+abscissa d b)-3*abscissa d t^2*slope d b t := by
  have hs : t+b ≠ 0 := by intro h; apply ht; linarith
  have H : (t+b)*slope d b t =
      abscissa d t^2+abscissa d b*abscissa d t+abscissa d b^2 := by
    unfold slope
    field_simp
  unfold translatedX
  linear_combination
    (2*abscissa d t+abscissa d b)*slope_mul_x (d := d) ht - slope d b t*H

private theorem slope_deriv {d : ℝ} (hd : d ≠ 0) {b t : ℝ} (ht : t ≠ -b) :
    HasDerivAt (slope d b) ((abscissa d t-translatedX d b t)/(3*abscissa d t^2)) t := by
  have hs : t+b ≠ 0 := by intro h; apply ht; linarith
  have hX := hasDerivAt_abscissa hd t
  have H := (((hX.pow 2).add (hX.const_mul (abscissa d b))).add_const
    (abscissa d b^2)).div ((hasDerivAt_id t).add_const b) hs
  change HasDerivAt (slope d b) _ t at H
  refine H.congr_deriv ?_
  have hp : 3*abscissa d t^2 ≠ 0 := by have := abscissa_pos hd t; positivity
  have hm : (t+b)*slope d b t =
      abscissa d t^2+abscissa d b*abscissa d t+abscissa d b^2 := by
    unfold slope
    field_simp
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, Pi.add_apply, Pi.pow_apply, mul_one]
  change ((2*abscissa d t * (2*t/(3*abscissa d t^2)) +
      abscissa d b*(2*t/(3*abscissa d t^2)))*(t+b) -
      (abscissa d t^2+abscissa d b*abscissa d t+abscissa d b^2))/(t+b)^2 = _
  rw [← hm, div_eq_div_iff (pow_ne_zero _ hs) hp]
  calc
    _ = (t+b)*(2*t*(2*abscissa d t+abscissa d b)-3*abscissa d t^2*slope d b t) := by
      field_simp [(abscissa_pos hd t).ne']
    _ = _ := by rw [← slope_identity (d := d) ht]; ring

/-- Derivative of the actual addition ordinate on both sides of the vertical. -/
theorem translatedY_deriv {d : ℝ} (hd : d ≠ 0) {b t : ℝ} (ht : t ≠ -b) :
    HasDerivAt (translatedY d b) ((abscissa d (translatedY d b t))^2/(abscissa d t)^2) t := by
  have hm := slope_deriv hd ht
  have hu := ((hm.pow 2).sub_const (abscissa d b)).sub (hasDerivAt_abscissa hd t)
  change HasDerivAt (translatedX d b) _ t at hu
  have H := ((hm.mul (hu.sub_const (abscissa d b))).add_const b).neg
  change HasDerivAt (translatedY d b) _ t at H
  refine H.congr_deriv ?_
  rw [← translatedX_eq hd ht]
  have hX := (abscissa_pos hd t).ne'
  have hs : t+b ≠ 0 := by intro h; apply ht; linarith
  have hM : (t+b)*slope d b t =
      abscissa d t^2+abscissa d b*abscissa d t+abscissa d b^2 := by
    unfold slope
    field_simp
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  have hU : translatedX d b t = (slope d b t)^2-abscissa d b-abscissa d t := rfl
  linear_combination -slope d b t * slope_mul_x (d := d) ht + hM -
    (2*translatedX d b t-abscissa d t-abscissa d b) * hU

theorem density_continuous {d : ℝ} (hd : d ≠ 0) : Continuous (density d) := by
  have hX : Continuous (abscissa d) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_abscissa hd t).continuousAt
  exact continuous_const.div (continuous_const.mul (hX.pow 2))
    (fun t => by have := abscissa_pos hd t; positivity)

def primitive (d t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, density d u

private theorem primitive_deriv {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    HasDerivAt (primitive d) (density d t) t := by
  have hc := density_continuous hd
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Invariant differential for translation by the actual point of ordinate
`b`, including at its nonvertical tangent. -/
theorem integrated_translation_deriv {d : ℝ} (hd : d ≠ 0) {b t : ℝ} (ht : t ≠ -b) :
    HasDerivAt (fun z => primitive d (translatedY d b z)-primitive d z) 0 t := by
  have H := ((primitive_deriv hd _).comp t (translatedY_deriv hd ht)).sub
    (primitive_deriv hd t)
  refine H.congr_deriv ?_
  unfold density
  have hX := (abscissa_pos hd t).ne'
  have hU := (abscissa_pos hd (translatedY d b t)).ne'
  field_simp
  ring

#print axioms add_ordinatePoint
#print axioms translatedY_deriv
#print axioms integrated_translation_deriv

private theorem abscissa_neg (d t : ℝ) : abscissa d (-t) = abscissa d t := by
  simp [abscissa]

private theorem density_pos {d : ℝ} (hd : d ≠ 0) (t : ℝ) : 0 < density d t := by
  unfold density
  have := abscissa_pos hd t
  positivity

private theorem density_even (d t : ℝ) : density d (-t) = density d t := by
  simp only [density, abscissa_neg]

private theorem primitive_odd (d t : ℝ) : primitive d (-t) = -primitive d t := by
  have H := intervalIntegral.integral_comp_neg (f := density d) (a := 0) (b := t)
  rw [neg_zero] at H
  simp only [density_even] at H
  unfold primitive
  rw [intervalIntegral.integral_symm (-t) 0, ← H]

/-- Integral from zero to the positive end of the affine chart. -/
def halfPeriod (d : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), density d t

private theorem density_integrable_Ioi {d : ℝ} (hd : d ≠ 0) :
    IntegrableOn (density d) (Ioi 0) := by
  have h₁ : IntegrableOn (density d) (Ioc 0 1) :=
    ((density_continuous hd).intervalIntegrable 0 1).1
  have h₂ : IntegrableOn (density d) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4/3:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)).mono' (density_continuous hd).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    have H : t ^ (2/3:ℝ) ≤ abscissa d t := by
      unfold abscissa
      have E := Real.rpow_natCast_mul ht'.le 2 (1/3:ℝ)
      norm_num at E
      rw [E]
      exact Real.rpow_le_rpow (sq_nonneg t) (by nlinarith [sq_nonneg d])
        (by norm_num)
    have hpos := Real.rpow_pos_of_pos ht' (2/3:ℝ)
    have hsq : (t ^ (2/3:ℝ))^2 = t^(4/3:ℝ) := by
      rw [← Real.rpow_mul_natCast ht'.le]
      congr 1
      norm_num
    rw [Real.norm_eq_abs, abs_of_pos (density_pos hd t), density,
      show (-4/3:ℝ) = -(4/3) by norm_num, Real.rpow_neg ht'.le, ← hsq, ← one_div]
    have A := mul_nonneg (sub_nonneg.mpr H) (add_nonneg hpos.le (abscissa_pos hd t).le)
    have B := sq_nonneg (abscissa d t)
    exact one_div_le_one_div_of_le (sq_pos_of_pos hpos) (by nlinarith only [A, B])
  rw [show Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 by
    exact (Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)).symm]
  exact h₁.union h₂

private theorem primitive_top {d : ℝ} (hd : d ≠ 0) :
    Tendsto (primitive d) atTop (𝓝 (halfPeriod d)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (density_integrable_Ioi hd) tendsto_id

private theorem primitive_bot {d : ℝ} (hd : d ≠ 0) :
    Tendsto (primitive d) atBot (𝓝 (-halfPeriod d)) := by
  simpa only [Function.comp_def, primitive_odd, neg_neg] using
    ((primitive_top hd).comp tendsto_neg_atBot_atTop).neg

private theorem translatedY_bot_right {d : ℝ} (hd : d ≠ 0) (b : ℝ) :
    Tendsto (translatedY d b) (𝓝[>] (-b)) atBot := by
  have hx : Tendsto (abscissa d) (𝓝[>] (-b)) (𝓝 (abscissa d b)) := by
    rw [← abscissa_neg d b]
    exact (hasDerivAt_abscissa hd (-b)).continuousAt.continuousWithinAt
  have hz : Tendsto (fun t : ℝ => t+b) (𝓝[>] (-b)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have C : Continuous (fun t : ℝ => t+b) := by fun_prop
      have H : Tendsto (fun t : ℝ => t+b) (𝓝[>] (-b)) (𝓝 (-b+b)) :=
        C.continuousAt.continuousWithinAt
      simpa only [neg_add_cancel] using H
    · filter_upwards [self_mem_nhdsWithin (a := -b) (s := Ioi (-b))] with t ht
      exact show 0 < t+b from by linarith only [show -b < t from ht]
  have hm : Tendsto (slope d b) (𝓝[>] (-b)) atTop := by
    unfold slope
    simp only [div_eq_mul_inv]
    refine Tendsto.pos_mul_atTop ?_
      (((hx.pow 2).add (tendsto_const_nhds.mul hx)).add tendsto_const_nhds)
      hz.inv_tendsto_nhdsGT_zero
    have := abscissa_pos hd b
    positivity
  have hm2 := (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp hm
  have hm3 := (tendsto_pow_atTop (show (3:ℕ) ≠ 0 by decide)).comp hm
  have hf : Tendsto (fun t => (2*abscissa d b+abscissa d t)/(slope d b t)^2-1)
      (𝓝[>] (-b)) (𝓝 (-1)) := by
    simpa only [zero_sub, Function.comp_def] using
      ((tendsto_const_nhds (x := 2*abscissa d b)).add hx).div_atTop hm2 |>.sub_const 1
  have H := hf.neg_mul_atTop (by norm_num) hm3
  have H' : Tendsto (fun t => ((2*abscissa d b+abscissa d t)/(slope d b t)^2-1) *
      (slope d b t)^3-b) (𝓝[>] (-b)) atBot := by
    refine tendsto_atBot.2 fun z => ?_
    filter_upwards [H.eventually_le_atBot (z+b)] with t ht
    dsimp [Function.comp_def] at ht
    linarith only [ht]
  refine H'.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with t ht
  unfold translatedY translatedX
  field_simp [ht.ne']
  ring

private theorem translation_constant_right {d : ℝ} (hd : d ≠ 0) (b : ℝ) :
    ∀ t ∈ Ioi (-b),
      primitive d (translatedY d b t)-primitive d t = primitive d b-halfPeriod d := by
  let f := fun t => primitive d (translatedY d b t)-primitive d t
  have hc : ∀ t ∈ Ioi (-b), HasDerivAt f 0 t :=
    fun t ht => integrated_translation_deriv hd (show -b < t from ht).ne'
  have heq : ∀ ⦃x y : ℝ⦄, x ∈ Ioi (-b) → y ∈ Ioi (-b) → f x = f y := by
    have hseg (x y : ℝ) (hx : x ∈ Ioi (-b)) (hxy : x ≤ y) : f y = f x := by
      have hh (t) (ht : t ∈ Icc x y) : HasDerivAt f 0 t :=
        hc t (lt_of_lt_of_le hx ht.1)
      exact eq_of_has_deriv_right_eq
        (fun t ht => (hh t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
        (fun t _ => (hasDerivAt_const t (f x)).hasDerivWithinAt)
        (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
        continuous_const.continuousOn rfl y ⟨hxy, le_rfl⟩
    intro x y hx hy
    rcases le_total x y with h | h
    · exact (hseg x y hx h).symm
    · exact hseg y x hy h
  intro t ht
  have hlim : Tendsto f (𝓝[>] (-b)) (𝓝 (primitive d b-halfPeriod d)) := by
    have H := ((primitive_bot hd).comp (translatedY_bot_right hd b)).sub
      (primitive_deriv hd (-b)).continuousAt.continuousWithinAt
    rw [primitive_odd] at H
    simpa only [Function.comp_def, neg_sub_neg] using H
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin (a := -b) (s := Ioi (-b))] with z hz
      exact heq ht hz)) hlim

private theorem translatedY_neg (d b t : ℝ) :
    translatedY d (-b) (-t) = -translatedY d b t := by
  have hm : slope d (-b) (-t) = -slope d b t := by
    simp only [slope, abscissa_neg, ← neg_add, div_neg]
  simp only [translatedY, translatedX, hm, abscissa_neg, neg_sq]
  ring

private theorem translation_constant_left {d : ℝ} (hd : d ≠ 0) {b t : ℝ} (ht : t < -b) :
    primitive d (translatedY d b t)-primitive d t = primitive d b+halfPeriod d := by
  have H := translation_constant_right hd (-b) (-t) (by simpa using neg_lt_neg ht)
  rw [translatedY_neg, primitive_odd, primitive_odd, primitive_odd] at H
  linarith only [H]

/-- Period in the normalization giving positive Fermat tails. -/
def period (d : ℝ) : ℝ := 36*halfPeriod d

def lift (d t : ℝ) : ℝ := 18*(halfPeriod d-primitive d t)

private theorem add_ordinatePoint_opposite {d : ℝ} (hd : d ≠ 0) (b : ℝ) :
    ordinatePoint hd b+ordinatePoint hd (-b) = 0 := by
  unfold ordinatePoint
  exact Affine.Point.add_of_Y_eq (abscissa_neg d b).symm
    (by simp [realModel_eq_curve])

private theorem lift_add {d : ℝ} (hd : d ≠ 0) (b t : ℝ) :
    (if t = -b then (0 : AddCircle (period d))
      else ((lift d (translatedY d b t) : ℝ) : AddCircle (period d))) =
      (lift d b : AddCircle (period d))+(lift d t : AddCircle (period d)) := by
  rcases lt_trichotomy t (-b) with h | h | h
  · rw [if_neg h.ne, ← AddCircle.coe_add]
    have H := translation_constant_left hd h
    rw [show lift d b+lift d t = lift d (translatedY d b t)+period d by
      unfold lift period
      linarith only [H]]
    exact (AddCircle.coe_add_period (period d) _).symm
  · rw [h, if_pos rfl, ← AddCircle.coe_add]
    rw [show lift d b+lift d (-b) = period d by rw [lift, lift, primitive_odd]; unfold period; ring]
    exact (AddCircle.coe_period _).symm
  · rw [if_neg h.ne', ← AddCircle.coe_add]
    exact congrArg (fun q : ℝ => (q : AddCircle (period d))) (by
      have H := translation_constant_right hd b t h
      unfold lift
      linarith only [H])

/-- Abel–Jacobi for the actual real group of the negative twist, via its
global ordinate chart. This construction needs no analytic group instance. -/
def realLog {d : ℝ} (hd : d ≠ 0) : RealPoint d →+ AddCircle (period d) where
  toFun
  | .zero => 0
  | .some _ t _ => (lift d t : AddCircle (period d))
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x,b,hx⟩) (_ | ⟨y,t,hy⟩)
    any_goals simp only [← Affine.Point.zero_def, zero_add, add_zero]
    obtain rfl := abscissa_unique (affine_eqn hx)
    obtain rfl := abscissa_unique (affine_eqn hy)
    change (match ordinatePoint hd b + ordinatePoint hd t with
      | .zero => 0
      | .some _ v _ => (lift d v : AddCircle (period d))) = _
    by_cases h : t = -b
    · subst t
      rw [add_ordinatePoint_opposite]
      have H := lift_add hd b (-b)
      rw [if_pos (show -b = -b from rfl)] at H
      exact H
    · rw [add_ordinatePoint hd h]
      simpa only [if_neg h, ordinatePoint] using lift_add hd b t


private theorem primitive_increasing {d : ℝ} (hd : d ≠ 0) : StrictMono (primitive d) := by
  intro t s hts
  have C := density_continuous hd
  have H := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (C.intervalIntegrable 0 t) (C.intervalIntegrable t s)
  have p := intervalIntegral.intervalIntegral_pos_of_pos
    (C.intervalIntegrable t s) (density_pos hd) hts
  unfold primitive
  linarith only [H, p]

private theorem primitive_lt_halfPeriod {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    primitive d t < halfPeriod d := by
  have H : primitive d (t+1) ≤ halfPeriod d := ge_of_tendsto (primitive_top hd)
    ((eventually_ge_atTop (t+1)).mono fun u hu => (primitive_increasing hd).monotone hu)
  exact ((primitive_increasing hd) (by linarith : t < t+1)).trans_le H

private theorem lift_mem {d : ℝ} (hd : d ≠ 0) (t : ℝ) : lift d t ∈ Ioo 0 (period d) := by
  have h₁ := primitive_lt_halfPeriod hd t
  have h₂ := primitive_lt_halfPeriod hd (-t)
  rw [primitive_odd] at h₂
  unfold lift period
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem period_pos {d : ℝ} (hd : d ≠ 0) : 0 < period d :=
  (lift_mem hd 0).1.trans (lift_mem hd 0).2

/-- The actual log embeds the affine chart as one full open turn of the circle. -/
theorem realLog_injective {d : ℝ} (hd : d ≠ 0) : Function.Injective (realLog hd) := by
  let _ : Fact (0 < period d) := ⟨period_pos hd⟩
  have zero_mem : (0:ℝ) ∈ Ico 0 (0+period d) := by simpa using period_pos hd
  have hmem (t : ℝ) : lift d t ∈ Ico 0 (0+period d) := by
    simpa only [zero_add] using Ioo_subset_Ico_self (lift_mem hd t)
  intro P Q h
  rcases P with _ | ⟨x,b,hx⟩ <;> rcases Q with _ | ⟨y,t,hy⟩
  · rfl
  · change ((0:ℝ) : AddCircle (period d)) = (lift d t : AddCircle (period d)) at h
    exact False.elim ((lift_mem hd t).1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico zero_mem (hmem t)).mp h))
  · change (lift d b : AddCircle (period d)) = ((0:ℝ) : AddCircle (period d)) at h
    exact False.elim ((lift_mem hd b).1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem b) zero_mem).mp h))
  · change (lift d b : AddCircle (period d)) = (lift d t : AddCircle (period d)) at h
    have H := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem b) (hmem t)).mp h
    have hbt : b = t := (primitive_increasing hd).injective (by unfold lift at H; linarith only [H])
    rcases hbt with rfl
    rw [Affine.Point.some.injEq]
    exact ⟨(abscissa_unique (affine_eqn hx)).trans (abscissa_unique (affine_eqn hy)).symm,rfl⟩

#print axioms realLog
#print axioms realLog_injective

open WholeSquareAxialLogDeterminantPhysical (tail kernel)

/-- The nonnegative cube root of the cube parameter on the marked arc. -/
def cubeRootAt (a w : ℝ) : ℝ := (w+a)^(1/3:ℝ)

private theorem root_cube {a w : ℝ} (h : 0 ≤ w+a) : cubeRootAt a w ^ 3 = w+a := by
  unfold cubeRootAt
  rw [← Real.rpow_mul_natCast h]
  norm_num

private theorem root_pos {a w : ℝ} (h : 0 < w+a) : 0 < cubeRootAt a w :=
  Real.rpow_pos_of_pos h _

private theorem root_deriv {a w : ℝ} (h : 0 < w+a) :
    HasDerivAt (cubeRootAt a) (1/(3*cubeRootAt a w^2)) w := by
  have H := ((hasDerivAt_id w).add_const a).rpow_const (p := (1/3:ℝ)) (Or.inl h.ne')
  change HasDerivAt (cubeRootAt a) _ w at H
  refine H.congr_deriv ?_
  unfold cubeRootAt
  rw [← Real.rpow_mul_natCast h.le]
  have E : (1/3:ℝ)-1 = -((1/3:ℝ)*(2:ℕ)) := by norm_num
  simp only [id_eq]
  rw [E, Real.rpow_neg h.le]
  ring

private def sumSquares (u v : ℝ) := u^2+u*v+v^2

private def fermatY (a b w : ℝ) : ℝ :=
  36*sumSquares (cubeRootAt a w) (cubeRootAt b w)*(cubeRootAt a w+cubeRootAt b w)

private theorem fermatX {a b w : ℝ} (ha : 0 ≤ w+a) (hb : 0 ≤ w+b) :
    abscissa (b-a) (fermatY a b w) = 12*sumSquares (cubeRootAt a w) (cubeRootAt b w) := by
  symm
  apply abscissa_unique
  have he : b-a = (cubeRootAt b w-cubeRootAt a w)*sumSquares (cubeRootAt a w) (cubeRootAt b w) := by
    unfold sumSquares
    linear_combination root_cube ha - root_cube hb
  rw [he]
  unfold fermatY sumSquares
  ring

private theorem fermatY_deriv {a b w : ℝ} (ha : 0 < w+a) (hb : 0 < w+b) :
    HasDerivAt (fermatY a b)
      (24*sumSquares (cubeRootAt a w) (cubeRootAt b w)^2/(cubeRootAt a w^2*cubeRootAt b w^2)) w := by
  have hu := root_deriv ha
  have hv := root_deriv hb
  have H := (((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)).const_mul 36
  have HD := H.mul (hu.add hv)
  change HasDerivAt (fermatY a b) _ w at HD
  refine HD.congr_deriv ?_
  unfold sumSquares
  have hn := (root_pos ha).ne'
  have hm := (root_pos hb).ne'
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

private theorem fermat_pullback {a b w : ℝ} (ha : 0 < w+a) (hb : 0 < w+b) :
    |24*sumSquares (cubeRootAt a w) (cubeRootAt b w)^2/(cubeRootAt a w^2*cubeRootAt b w^2)| *
      (18*density (b-a) (fermatY a b w)) = kernel a b w := by
  have hu := root_pos ha
  have hv := root_pos hb
  have hS : 0 < sumSquares (cubeRootAt a w) (cubeRootAt b w) := by unfold sumSquares; positivity
  have hh : 0 ≤ 24*sumSquares (cubeRootAt a w) (cubeRootAt b w)^2/(cubeRootAt a w^2*cubeRootAt b w^2) := by
    positivity
  rw [abs_of_nonneg hh, density, fermatX ha.le hb.le, kernel, Real.rpow_neg (by positivity),
    Real.mul_rpow ha.le hb.le]
  have sq (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/3:ℝ)) ^ 2 = x ^ (2/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  rw [← sq _ ha.le, ← sq _ hb.le]
  change _ = (cubeRootAt a w^2 * cubeRootAt b w^2)⁻¹
  field_simp [hu.ne', hv.ne', hS.ne']
  norm_num

private theorem fermatY_strict {a b c : ℝ} (ha : 0 < c+a) (hab : a < b) :
    StrictMonoOn (fermatY a b) (Ici c) := by
  intro x hx y _ hxy
  have xp : 0 < x+a := by linarith only [ha, (show c ≤ x from hx)]
  have bp : 0 < x+b := by linarith only [xp, hab]
  have hu : cubeRootAt a x < cubeRootAt a y :=
    Real.rpow_lt_rpow xp.le (by linarith only [hxy]) (by norm_num)
  have hv : cubeRootAt b x < cubeRootAt b y :=
    Real.rpow_lt_rpow bp.le (by linarith only [hxy]) (by norm_num)
  have ux := root_pos xp
  have vx := root_pos bp
  have uy := ux.trans hu
  have hss : 0 ≤ sumSquares (cubeRootAt a x) (cubeRootAt b x) := by unfold sumSquares; positivity
  have hsum : sumSquares (cubeRootAt a x) (cubeRootAt b x) < sumSquares (cubeRootAt a y) (cubeRootAt b y) := by
    unfold sumSquares
    exact add_lt_add (add_lt_add
      (pow_lt_pow_left₀ hu ux.le (by decide)) (mul_lt_mul hu hv.le vx uy.le))
      (pow_lt_pow_left₀ hv vx.le (by decide))
  exact mul_lt_mul (mul_lt_mul_of_pos_left hsum (by norm_num))
    (add_le_add hu.le hv.le) (add_pos ux vx)
    (mul_nonneg (by norm_num) (hss.trans hsum.le))

private theorem fermatY_image {a b c : ℝ} (ha : 0 < c+a) (hab : a < b) :
    fermatY a b '' Ioi c = Ioi (fermatY a b c) := by
  have inc := fermatY_strict ha hab
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact inc (mem_Ici.mpr (le_refl c)) (Ioi_subset_Ici_self hx) hx
  · intro hy
    let B := max c (y/36-a)+1
    have hcB : c < B := by unfold B; linarith only [le_max_left c (y/36-a)]
    have Ba : 0 < B+a := by linarith only [ha, hcB]
    have Bb : 0 < B+b := by linarith only [Ba, hab]
    have lo : 36*(B+a) ≤ fermatY a b B := by
      apply sub_nonneg.mp
      unfold fermatY sumSquares
      rw [← root_cube Ba.le]
      have := root_pos Ba
      have := root_pos Bb
      ring_nf
      positivity
    have hi : y < fermatY a b B := by
      have l := le_max_right c (y/36-a)
      dsimp [B] at lo
      linarith only [lo, l]
    have cont : ContinuousOn (fermatY a b) (Icc c B) := by
      intro t ht
      have hta : 0 < t+a := by linarith only [ha, ht.1]
      exact (fermatY_deriv hta (by linarith only [hta, hab])).continuousAt.continuousWithinAt
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hcB.le cont ⟨hy.le, hi.le⟩
    have ht'' : c < t := by
      by_contra! h
      have he := le_antisymm h ht.1
      exact (show fermatY a b c < y from hy).ne (by simpa only [he] using ht')
    exact ⟨t, ht'', ht'⟩

private theorem lift_eq_ordinate_tail {d : ℝ} (hd : d ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    lift d t = ∫ y in Ioi t, 18*density d y := by
  rw [integral_const_mul]
  have H := intervalIntegral.integral_Ioi_sub_Ioi (density_integrable_Ioi hd) ht
  unfold lift halfPeriod primitive
  linarith only [H]

/-- The positive Fermat tail is exactly the ordinate log lift, with factor 18
in the real period and the differential. -/
theorem lift_eq_fermat_tail {a b c : ℝ} (ha : 0 < c+a) (hab : a < b) :
    lift (b-a) (fermatY a b c) = tail a b c := by
  have hb : 0 < c+b := by linarith only [ha, hab]
  have yy : 0 ≤ fermatY a b c := by
    unfold fermatY sumSquares
    have := root_pos ha
    have := root_pos hb
    positivity
  rw [lift_eq_ordinate_tail (sub_ne_zero.mpr hab.ne') yy]
  have H := integral_image_eq_integral_abs_deriv_smul (s := Ioi c) (f := fermatY a b)
    (f' := fun w => 24*sumSquares (cubeRootAt a w) (cubeRootAt b w)^2/(cubeRootAt a w^2*cubeRootAt b w^2))
    measurableSet_Ioi
    (fun w hw => by
      have wa : 0 < w+a := by linarith only [ha, (show c < w from hw)]
      exact (fermatY_deriv wa (by linarith only [wa, hab])).hasDerivWithinAt)
    ((fermatY_strict ha hab).injOn.mono Ioi_subset_Ici_self) (fun y => 18*density (b-a) y)
  rw [fermatY_image ha hab] at H
  unfold tail
  rw [H]
  exact setIntegral_congr_fun measurableSet_Ioi fun w hw => by
    have wa : 0 < w+a := by linarith only [ha, (show c < w from hw)]
    exact fermat_pullback wa (by linarith only [wa, hab])

/-- The class of the positive tail is the logarithm of the actual Fermat mark. -/
theorem realLog_mark {a b c : ℝ} (ha : 0 < c+a) (hab : a < b)
    (hm : cubeRootAt b c ^ 3-cubeRootAt a c ^ 3 = b-a) :
    realLog (sub_ne_zero.mpr hab.ne') (realMark (sub_ne_zero.mpr hab.ne') hm) =
      (tail a b c : AddCircle (period (b-a))) := by
  have hb : 0 < c+b := by linarith only [ha, hab]
  have he : b-a = (cubeRootAt b c-cubeRootAt a c)*sumSquares (cubeRootAt a c) (cubeRootAt b c) := by
    unfold sumSquares
    linear_combination -hm
  have hs : cubeRootAt b c-cubeRootAt a c ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    exact (sub_ne_zero.mpr hab.ne') he
  have hy : 36*(b-a)*(cubeRootAt a c+cubeRootAt b c)/(cubeRootAt b c-cubeRootAt a c) = fermatY a b c := by
    rw [he, fermatY]
    field_simp
  change ((lift (b-a) (36*(b-a)*(cubeRootAt a c+cubeRootAt b c)/(cubeRootAt b c-cubeRootAt a c)) : ℝ) :
    AddCircle (period (b-a))) = _
  rw [hy, lift_eq_fermat_tail ha hab]

#print axioms lift_eq_fermat_tail
#print axioms realLog_mark

private theorem log_ordinate {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    realLog hd (ordinatePoint hd t) = (lift d t : AddCircle (period d)) := rfl

private theorem flex_lift {d : ℝ} (hd : 0 < d) : 3*lift d (36*d) = period d := by
  let b := 36*d
  have hb : 0 < b := by dsimp [b]; positivity
  have hbneg : b ≠ -b := by linarith
  have hC : abscissa d b^3 = 1728*d^2 := by rw [abscissa_cube]; unfold b; ring
  have hS : slope d b b ^ 2 = 3*abscissa d b := by
    have H : b+b ≠ 0 := by linarith
    unfold slope
    field_simp
    dsimp only [b] at hC ⊢
    linear_combination 9*abscissa d (36*d)*hC
  have hY : translatedY d b b = -b := by
    unfold translatedY translatedX
    rw [hS]
    ring
  have hneg : ordinatePoint hd.ne' (-b) = -ordinatePoint hd.ne' b := by
    unfold ordinatePoint
    rw [Affine.Point.neg_some, Affine.Point.some.injEq, realModel_eq_curve, negY_c, abscissa_neg]
    exact ⟨rfl,rfl⟩
  have h₃ : (3:ℕ) • ordinatePoint hd.ne' b = 0 := by
    rw [show (3:ℕ) = 2+1 by norm_num, add_nsmul, two_nsmul, one_nsmul,
      add_ordinatePoint hd.ne' hbneg, hY, hneg, neg_add_cancel]
  have hq : ((3*lift d b : ℝ) : AddCircle (period d)) = 0 := by
    simpa only [map_nsmul, map_zero, log_ordinate, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      Nat.cast_ofNat] using congrArg (realLog hd.ne') h₃
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (period d)).mp hq
  rw [zsmul_eq_mul] at hk
  have p := period_pos hd.ne'
  have l := (lift_mem hd.ne' b).1
  have j := (primitive_increasing hd.ne') hb
  have z : primitive d 0 = 0 := by simp [primitive]
  rw [z] at j
  have lt : 3*lift d b < 2*period d := by
    unfold lift period
    have hp : 0 < halfPeriod d := by unfold period at p; linarith only [p]
    linarith only [j, hp]
  have kpos : 0 < (k:ℝ) := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h p.le, hk, l]
  have klt : (k:ℝ) < 2 := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h p.le, hk, lt]
  have k1 : k = 1 := by
    have q₁ : 0 < k := by exact_mod_cast kpos
    have q₂ : k < 2 := by exact_mod_cast klt
    omega
  simpa only [k1, Int.cast_one, one_mul] using hk.symm

/-- Positive Fermat marks are strictly inside the first third of the actual
period. Their first boundary is the flex of ordinate `36*(b-a)`. -/
theorem tail_arc {a b c : ℝ} (ha : 0 < c+a) (hab : a < b) :
    0 < tail a b c ∧ 3*tail a b c < period (b-a) := by
  have hn := sub_pos.mpr hab
  have hb : 0 < c+b := by linarith only [ha, hab]
  have H : 36*(b-a) < fermatY a b c := by
    apply sub_pos.mp
    have S : fermatY a b c-36*(b-a) = 72*(cubeRootAt a c)^3 +
        72*cubeRootAt a c*cubeRootAt b c*(cubeRootAt a c+cubeRootAt b c) := by
      unfold fermatY sumSquares
      linear_combination 36*root_cube hb.le - 36*root_cube ha.le
    rw [S]
    have := root_pos ha
    have := root_pos hb
    positivity
  rw [← lift_eq_fermat_tail ha hab]
  refine ⟨(lift_mem hn.ne' _).1, ?_⟩
  have L := (primitive_increasing hn.ne') H
  have M := flex_lift hn
  unfold lift at M ⊢
  linarith only [L, M]

/-- The strict ordering of the actual log lifts as the cube offset increases. -/
theorem tail_strict {a b c C : ℝ} (ha : 0 < c+a) (hab : a < b) (h : c < C) :
    tail a b C < tail a b c := by
  have H := fermatY_strict ha hab (le_refl c) h.le h
  have J := (primitive_increasing (sub_ne_zero.mpr hab.ne')) H
  rw [← lift_eq_fermat_tail ha hab, ← lift_eq_fermat_tail (by linarith only [h, ha]) hab]
  unfold lift
  linarith only [J]

#print axioms tail_arc
#print axioms tail_strict

end
end OMA.SemiMagicCubes.WholeSquareAxialRealLogTranslation

