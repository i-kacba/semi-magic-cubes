import WholeSquarePhasePartitionTotal

/-! A rational feasibility test for the joint size inequalities.

Each coordinate is a logarithmic exponent, normalized by the largest root.
A size bound by a fixed constant times a monomial gives a weak linear
inequality at this scale. The certificate is about these inequalities only.
It asserts feasibility in the rational relaxation, without an integer grid. -/

namespace OMA.SemiMagicCubes.WholeSquareJointLogBudget

open SixGapSharpness (indexPair)

structure Gap where
  size : ℚ
  steps : Fin 3 → ℚ
  n0 : ℚ
  n2 : ℚ
  a : ℚ
  b : ℚ

def Gap.l (g : Gap) : ℚ := g.n2 + g.a + g.b
def Gap.stepSum (g : Gap) : ℚ := g.steps 0 + g.steps 1 + g.steps 2

/-- The gap and factorization identities, with the pointwise gcd/lcm bounds.
The sum of the largest and median prime depths is at most the sum of all
three depths, giving the last constraint after taking sizes. -/
def Gap.Fits (g : Gap) : Prop :=
  0 ≤ g.n0 ∧ 0 ≤ g.n2 ∧ 0 ≤ g.a ∧ 0 ≤ g.b ∧
  g.size = g.n0 + g.l ∧
  (∀ j, 0 ≤ g.steps j ∧ 3 * g.steps j ≤ g.size ∧
    g.steps j ≤ g.l ∧ g.n0 ≤ g.size - g.steps j) ∧
  g.l + g.n2 ≤ g.stepSum

structure Axis where
  gap : Fin 3 → Gap
  secant : ℚ
  secantGcd : ℚ
  determinantGcd : ℚ
  rawSelected : ℚ
  selectedGcd : ℚ
  uSelected : ℚ
  eSelected : ℚ

def Axis.small (a : Axis) : ℚ := min (a.gap 0).size (a.gap 2).size
def Axis.span (a : Axis) : ℚ := (a.gap 1).size
def Axis.product (a : Axis) : ℚ := (a.gap 0).size + (a.gap 1).size + (a.gap 2).size
def Axis.steps (a : Axis) : ℚ := (a.gap 0).stepSum + (a.gap 1).stepSum + (a.gap 2).stepSum
def Axis.n0 (a : Axis) : ℚ := (a.gap 0).n0 + (a.gap 1).n0 + (a.gap 2).n0
def Axis.n2 (a : Axis) : ℚ := (a.gap 0).n2 + (a.gap 1).n2 + (a.gap 2).n2
def Axis.a (a : Axis) : ℚ := (a.gap 0).a + (a.gap 1).a + (a.gap 2).a
def Axis.b (a : Axis) : ℚ := (a.gap 0).b + (a.gap 1).b + (a.gap 2).b
def Axis.f (a : Axis) : ℚ := a.n0 + a.n2 + a.b + a.secantGcd
def Axis.quotient (a : Axis) : ℚ := a.f - a.determinantGcd
def Axis.selected (a : Axis) : ℚ := a.rawSelected - a.selectedGcd

/-- (F) and its quotient keep the selected powers on this axis.
The two measured cofactors can retain less than the selected quotient. -/
def Axis.Fits (a : Axis) : Prop :=
  (∀ i, (a.gap i).Fits) ∧
  a.span = max (a.gap 0).size (a.gap 2).size ∧
  a.product = a.n0 + a.n2 + a.a + a.b ∧
  0 ≤ a.secantGcd ∧ a.secantGcd ≤ min a.a a.secant ∧
  a.f ≤ a.product ∧
  0 ≤ a.selectedGcd ∧ a.selectedGcd ≤ min a.rawSelected a.determinantGcd ∧
  a.rawSelected ≤ a.f ∧ a.selected ≤ a.quotient ∧
  0 ≤ a.uSelected ∧ a.uSelected ≤ a.selected ∧
  0 ≤ a.eSelected ∧ a.eSelected ≤ a.selected

structure Budget where
  roots : Fin 3 → Fin 3 → ℚ
  v : Axis
  h : Axis
  d : ℚ
  k : ℚ
  capturedK : ℚ
  line : ℚ
  rectangle : ℚ
  capturedD : ℚ
  incidence : ℚ
  rectangleBudget : ℚ
  twoAgreement : ℚ
  capturedE : ℚ
  uOutside : ℚ
  eOutside : ℚ

def Budget.z (x : Budget) : ℚ := x.roots 2 2
def Budget.first (x : Budget) : ℚ := x.roots 0 0
def Budget.minimum (x : Budget) : ℚ := min x.v.small x.h.small
def Budget.δ (x : Budget) : ℚ := x.v.product + x.h.product
def Budget.r (x : Budget) : ℚ := x.δ - x.capturedK
def Budget.steps (x : Budget) : ℚ := x.v.steps + x.h.steps
def Budget.x (x : Budget) : ℚ := x.incidence + x.rectangleBudget + x.twoAgreement
def Budget.u (x : Budget) : ℚ := x.r - x.line - x.rectangle - x.capturedD
def Budget.e (x : Budget) : ℚ := x.r - x.capturedE

def Budget.Geometry (x : Budget) : Prop :=
  x.z = 1 ∧ 0 ≤ x.first ∧ x.first ≤ x.z ∧
  x.v.Fits ∧ x.h.Fits ∧
  (∀ i j, (x.v.gap i).size = (x.v.gap i).steps j + 2 * x.roots (indexPair i).2 j) ∧
  (∀ i j, (x.h.gap i).size = (x.h.gap i).steps j + 2 * x.roots j (indexPair i).2) ∧
  max (3 * x.z) (3 * x.first) = max (3 * x.first) (max x.v.span x.h.span) ∧
  -- SortedRootGrid and the size of the least cube gap.
  2 * x.first ≤ x.minimum ∧ 4 * x.z ≤ 3 * x.minimum ∧
  -- WholeSquareUniformGap.height_twelfth and WholeSquareUniformGap.product_floor,
  -- WholeSquareOuterSpanFloor.gap_product_floor.
  6 * x.z ≤ x.v.product ∧ 6 * x.z ≤ x.h.product ∧
  6 * x.minimum ≤ x.δ ∧ 2 * x.minimum + 2 * x.v.span + 2 * x.h.span ≤ x.δ ∧
  -- WholeSquareAspectSteps.aspect_steps and WholeSquarePairContentHeight.rootSteps_cube_lt.
  2 * max x.v.span x.h.span + x.steps ≤ x.δ + 2 * min x.v.span x.h.span ∧
  3 * x.steps ≤ 5 * x.minimum + 41 * x.z ∧
  -- The chosen minimum is on the lower vertical pair, so the secant bounds
  -- are WholeSquareRowProduct.lower_row_bound and its horizontal counterpart.
  x.minimum = (x.v.gap 0).size ∧
  3 * x.v.secant ≤ 4 * x.minimum + 9 * x.z ∧
  2 * x.h.secant ≤ 5 * x.minimum + 2 * x.z

def Budget.Credits (x : Budget) : Prop :=
  0 ≤ x.d ∧ 0 ≤ x.k ∧ 0 ≤ x.capturedK ∧ x.capturedK ≤ x.k ∧
  -- WholeSquareUniformGap.one_axis on both axes and det_sixth_lt_product.
  3 * x.d ≤ (x.v.gap 0).size + (x.v.gap 2).size + x.h.span ∧
  3 * x.d ≤ (x.h.gap 0).size + (x.h.gap 2).size + x.v.span ∧
  6 * x.d ≤ x.δ ∧
  -- WholeSquareMixedResidualHeight.minor_ninth and residual_ninth.
  9 * x.k ≤ x.δ ∧ 8 * x.δ ≤ 9 * x.r ∧
  -- WholeSquareJointRectangleResidual.delta_lower uses the joint LT upper bound.
  0 ≤ x.line ∧ 0 ≤ x.rectangle ∧ 2 * (x.line + x.rectangle) ≤ x.δ ∧
  x.line + x.rectangle ≤ x.r ∧
  0 ≤ x.capturedD ∧ x.capturedD ≤ min x.d (x.r - x.line - x.rectangle) ∧
  -- WholeSquareTwoAgreements.joint_steps also charges inert exponents with weights.
  x.line ≤ x.incidence ∧ x.rectangle ≤ x.rectangleBudget ∧ 0 ≤ x.twoAgreement ∧
  7 * x.incidence + 4 * x.rectangleBudget + 4 * x.twoAgreement ≤ 2 * x.steps ∧
  2 * x.x + 2 * max x.v.span x.h.span ≤ x.δ + 2 * min x.v.span x.h.span ∧
  0 ≤ x.capturedE ∧ x.capturedE ≤ min x.r (x.d + x.x) ∧
  -- Both axes use the same D and K; the selected prime supports are disjoint.
  x.v.determinantGcd ≤ x.d + x.k ∧ x.h.determinantGcd ≤ x.d + x.k ∧
  x.v.selectedGcd + x.h.selectedGcd ≤ x.d + x.k

def Budget.Cofactors (x : Budget) : Prop :=
  0 ≤ x.uOutside ∧ 0 ≤ x.eOutside ∧
  x.u = x.v.uSelected + x.h.uSelected + x.uOutside ∧
  x.e = x.v.eSelected + x.h.eSelected + x.eOutside ∧
  -- WholeSquareJointRectangleResidual.delta_lower and gap_lower give U_*'s bounds.
  -- WholeSquareAspectResidual.aspect_lower and WholeSquareCubicCofactor.height_lower give E's.
  2 * x.δ ≤ 9 * x.u ∧ 12 * x.minimum ≤ 9 * x.u ∧
  4 * x.δ + 18 * max x.v.span x.h.span ≤ 18 * x.e + 18 * min x.v.span x.h.span ∧
  88 * x.z ≤ 27 * x.e

private def triple {T : Type*} (x y z : T) (i : Fin 3) : T :=
  if i = 0 then x else if i = 1 then y else z

@[local simp] private theorem triple_zero {T : Type*} (x y z : T) : triple x y z 0 = x := rfl
@[local simp] private theorem triple_one {T : Type*} (x y z : T) : triple x y z 1 = y := rfl
@[local simp] private theorem triple_two {T : Type*} (x y z : T) : triple x y z 2 = z := rfl

@[local simp] private theorem pair_upper_zero : (indexPair 0).2 = 1 := rfl
@[local simp] private theorem pair_upper_one : (indexPair 1).2 = 2 := rfl
@[local simp] private theorem pair_upper_two : (indexPair 2).2 = 2 := rfl

private theorem three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private def shortVertical : Gap :=
  ⟨3/2, triple (1/6) (1/10) (1/10), 5/4, 1/10, 1/20, 1/10⟩
private def longVertical : Gap :=
  ⟨3, triple 1 1 1, 1, 4/5, 3/5, 3/5⟩
private def horizontal : Gap :=
  ⟨21/10, triple (7/10) (7/10) (1/10), 4/5, 1/5, 1/5, 9/10⟩

private def verticalAxis : Axis :=
  ⟨triple shortVertical longVertical longVertical, 5/2, 1, 7/10, 13/5, 3/10, 23/10, 23/10⟩
private def horizontalAxis : Axis :=
  ⟨fun _ => horizontal, 2, 1/2, 7/10, 12/5, 3/10, 21/10, 21/10⟩

def profile : Budget where
  roots := triple (triple (2/3) (7/10) (7/10)) (triple (2/3) (7/10) (7/10)) (fun _ => 1)
  v := verticalAxis
  h := horizontalAxis
  d := 28/15
  k := 13/15
  capturedK := 4/5
  line := 6/5
  rectangle := 16/5
  capturedD := 6/5
  incidence := 6/5
  rectangleBudget := 16/5
  twoAgreement := 0
  capturedE := 28/5
  uOutside := 3
  eOutside := 3

private theorem short_fits : shortVertical.Fits := by
  refine ⟨by norm_num [shortVertical], by norm_num [shortVertical], by norm_num [shortVertical],
    by norm_num [shortVertical], by norm_num [shortVertical, Gap.l], ?_, ?_⟩
  · intro j
    rcases three_cases j with rfl | rfl | rfl <;> norm_num [shortVertical, Gap.l]
  · norm_num [shortVertical, Gap.l, Gap.stepSum]

private theorem long_fits : longVertical.Fits := by
  refine ⟨by norm_num [longVertical], by norm_num [longVertical], by norm_num [longVertical],
    by norm_num [longVertical], by norm_num [longVertical, Gap.l], ?_, ?_⟩
  · intro j
    rcases three_cases j with rfl | rfl | rfl <;> norm_num [longVertical, Gap.l]
  · norm_num [longVertical, Gap.l, Gap.stepSum]

private theorem horizontal_fits : horizontal.Fits := by
  refine ⟨by norm_num [horizontal], by norm_num [horizontal], by norm_num [horizontal],
    by norm_num [horizontal], by norm_num [horizontal, Gap.l], ?_, ?_⟩
  · intro j
    rcases three_cases j with rfl | rfl | rfl <;> norm_num [horizontal, Gap.l]
  · norm_num [horizontal, Gap.l, Gap.stepSum]

private theorem v_fits : verticalAxis.Fits := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact short_fits
    · exact long_fits
    · exact long_fits
  · norm_num [verticalAxis, Axis.span, Axis.product, Axis.n0, Axis.n2, Axis.a, Axis.b,
      Axis.f, Axis.selected, Axis.quotient, shortVertical, longVertical, min_def, max_def]

private theorem h_fits : horizontalAxis.Fits := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> exact horizontal_fits
  · norm_num [horizontalAxis, Axis.span, Axis.product, Axis.n0, Axis.n2, Axis.a, Axis.b,
      Axis.f, Axis.selected, Axis.quotient, horizontal, min_def, max_def]

theorem feasible_geometry : profile.Geometry := by
  refine ⟨rfl, by norm_num [profile, Budget.first], by norm_num [profile, Budget.first, Budget.z],
    v_fits, h_fits, ?_, ?_, ?_⟩
  · intro i j
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
      norm_num [profile, verticalAxis, shortVertical, longVertical]
  · intro i j
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
      norm_num [profile, horizontalAxis, horizontal]
  · norm_num [profile, Budget.first, Budget.z, Budget.δ, Budget.minimum, Budget.steps,
      Axis.small, Axis.span, Axis.product, Axis.steps, Gap.stepSum, verticalAxis, horizontalAxis,
      shortVertical, longVertical, horizontal, min_def, max_def]

theorem feasible_credits : profile.Credits := by
  norm_num [Budget.Credits, profile, Budget.r, Budget.δ, Budget.x, Budget.steps,
    Axis.span, Axis.product, Axis.steps, Gap.stepSum, verticalAxis, horizontalAxis,
    shortVertical, longVertical, horizontal, min_def, max_def]

theorem feasible_cofactors : profile.Cofactors := by
  norm_num [Budget.Cofactors, profile, Budget.u, Budget.e, Budget.r, Budget.δ, Budget.minimum,
    Budget.z, Axis.small, Axis.span, Axis.product, verticalAxis, horizontalAxis, shortVertical,
    longVertical, horizontal, min_def, max_def]

theorem exact_margins :
    9 * profile.u - 11 * profile.minimum = 501/10 ∧
    profile.e - 3 * profile.z = 22/5 ∧
    9 * profile.uOutside - 11 * profile.minimum = 21/2 ∧
    profile.eOutside = 3 * profile.z ∧
    9 * profile.r - 8 * profile.δ = 33/5 ∧
    profile.δ - 6 * profile.d = 13/5 ∧
    profile.δ - 2 * (profile.line + profile.rectangle) = 5 ∧
    2 * profile.steps -
      (7 * profile.incidence + 4 * profile.rectangleBudget + 4 * profile.twoAgreement) = 8/15 ∧
    18 * profile.e + 18 * min profile.v.span profile.h.span -
      (4 * profile.δ + 18 * max profile.v.span profile.h.span) = 309/5 := by
  norm_num [profile, Budget.u, Budget.e, Budget.r, Budget.δ, Budget.minimum, Budget.z,
    Budget.steps, Axis.small, Axis.span, Axis.product, Axis.steps, Gap.stepSum,
    verticalAxis, horizontalAxis, shortVertical, longVertical, horizontal, min_def, max_def]

/-- For each horizontal gap, the common norm factor is charged against the
growth of the norm difference from rows 0 and 1. This is a constraint on the
profile, supplied by the pointwise norm-difference estimate. -/
def Budget.HorizontalNormDifferences (x : Budget) : Prop :=
  ∀ i : Fin 3,
    (x.h.gap i).n0 ≤ x.roots 1 (indexPair i).2 +
      max ((x.v.gap 0).steps (indexPair i).1) ((x.v.gap 0).steps (indexPair i).2)

theorem feasible_horizontal_norm_differences : profile.HorizontalNormDifferences := by
  intro i
  rcases three_cases i with rfl | rfl | rfl <;>
    norm_num [profile, horizontalAxis, horizontal, verticalAxis, shortVertical, max_def,
      show (indexPair 0).1 = 0 by rfl, show (indexPair 1).1 = 0 by rfl,
      show (indexPair 2).1 = 1 by rfl]

theorem feasible_but_exceeds_targets :
    ∃ x : Budget, x.Geometry ∧ x.Credits ∧ x.Cofactors ∧ x.HorizontalNormDifferences ∧
      11 * x.minimum < 9 * x.u ∧ 3 * x.z < x.e ∧
      11 * x.minimum < 9 * x.uOutside := by
  obtain ⟨hu, he, ho, -⟩ := exact_margins
  exact ⟨profile, feasible_geometry, feasible_credits, feasible_cofactors,
    feasible_horizontal_norm_differences,
    by linarith, by linarith, by linarith⟩

/-- A sufficient missing upper bound prices the measured outside contribution
and both selected carriers in the same budget. -/
theorem cap_from_joint_selected_and_outside {x : Budget} (hg : x.Geometry) (hc : x.Cofactors)
    (hu : 9 * (x.v.selected + x.h.selected + x.uOutside) ≤ 11 * x.minimum)
    (he : x.v.selected + x.h.selected + x.eOutside ≤ 3 * x.z) :
    9 * x.u ≤ 11 * x.minimum ∧ x.e ≤ 3 * x.z := by
  obtain ⟨_, _, _, hv, hh, _⟩ := hg
  obtain ⟨_, _, ue, ee, _⟩ := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, vu, _, ve⟩ := hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, wu, _, we⟩ := hh
  exact ⟨by linarith only [hu, ue, vu, wu], by linarith only [he, ee, ve, we]⟩

/-- The extra inert deletion comes from the portion outside the split set.
Its full exponent is charged against the same root-step budget. -/
def Budget.FitsAfterInert (x : Budget) (inert : ℚ) : Prop :=
  let q := x.e - inert
  0 ≤ inert ∧ inert ≤ x.eOutside ∧
  q = x.v.eSelected + x.h.eSelected + (x.eOutside - inert) ∧
  -- WholeSquareDoubleLineCofactorBudget.cofactor_joint_steps.
  7 * x.incidence + 4 * x.rectangleBudget + 4 * x.twoAgreement + 4 * inert ≤ 2 * x.steps ∧
  2 * (x.x + inert) + 2 * max x.v.span x.h.span ≤ x.δ + 2 * min x.v.span x.h.span ∧
  -- WholeSquareTransverseCofactor.transverse_spacing.
  2 * min x.v.span x.h.span ≤ 3 * x.minimum ∧
  -- WholeSquareDoubleLineCofactorAspect.aspect_lower_after_inert.
  4 * x.δ + 18 * max x.v.span x.h.span ≤ 18 * q + 18 * min x.v.span x.h.span ∧
  -- WholeSquareTransverseCofactor.height_lower.
  32 * x.z ≤ 9 * q

theorem feasible_after_inert :
    profile.FitsAfterInert (1/10) ∧
    2 * (profile.e - 1/10) - 7 * profile.z = 38/5 ∧
    7/2 * profile.z - (profile.eOutside - 1/10) = 3/5 := by
  norm_num [Budget.FitsAfterInert, profile, Budget.e, Budget.r, Budget.δ, Budget.x,
    Budget.minimum, Budget.z, Budget.steps, Axis.small, Axis.span, Axis.product,
    Axis.steps, Gap.stepSum, verticalAxis, horizontalAxis, shortVertical, longVertical,
    horizontal, min_def, max_def]

/-- The extra quantities from the two affine tables and the two norm determinants. -/
structure NormTable where
  mixed : Fin 3 → Fin 3 → ℚ
  minor : Fin 3 → Fin 3 → ℚ
  columnAffine : Fin 3 → ℚ
  rowAffine : Fin 3 → ℚ
  vNorm : ℚ
  hNorm : ℚ

private def sumThree (f : Fin 3 → ℚ) : ℚ := f 0 + f 1 + f 2

def NormTable.Fits (t : NormTable) (x : Budget) : Prop :=
  -- Both terms on the right of the bordered identity are positive,
  -- so the dominant exponent is their maximum at each rectangle.
  (∀ i j : Fin 3,
    x.d + t.mixed i j = max (x.k + t.minor i j) (t.rowAffine i + t.columnAffine j) ∧
    3 * t.minor i j ≤ (x.v.gap i).size + (x.h.gap j).size ∧
    3 * t.mixed i j ≤ min (x.v.gap i).size (x.h.gap j).size) ∧
  x.k ≤ max (t.mixed 0 0 + t.mixed 2 2) (t.mixed 0 2 + t.mixed 2 0) ∧
  max (t.mixed 0 2) (t.mixed 2 0) ≤ t.mixed 1 1 ∧
  t.vNorm + x.v.steps = x.v.product + sumThree t.columnAffine ∧
  t.hNorm + x.h.steps = x.h.product + sumThree t.rowAffine ∧
  x.v.n0 ≤ t.vNorm ∧ x.h.n0 ≤ t.hNorm ∧
  t.vNorm + t.hNorm + x.steps ≤
    x.δ + 3*x.d + t.mixed 0 2 + t.mixed 2 0 + t.mixed 1 1

def normProfile : NormTable where
  mixed := triple (triple (1/6) (1/6) (1/10)) (fun _ => 7/10) (fun _ => 7/10)
  minor := triple (triple (13/15) (13/15) (4/5)) (fun _ => 17/10) (fun _ => 17/10)
  columnAffine := triple (7/6) (7/6) (11/10)
  rowAffine := triple (13/15) (4/5) (4/5)
  vNorm := 137/30
  hNorm := 64/15

theorem feasible_joint_norm : normProfile.Fits profile := by
  refine ⟨?_, ?_⟩
  · intro i j
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
      norm_num [normProfile, profile, verticalAxis, horizontalAxis, shortVertical, longVertical,
        horizontal, min_def, max_def]
  · norm_num [normProfile, profile, Budget.δ, Budget.steps, Axis.steps, Axis.product,
      Axis.n0, Gap.stepSum, sumThree, verticalAxis, horizontalAxis, shortVertical,
      longVertical, horizontal, max_def]

/-- Zero is an admissible ramified exponent in this relaxation. The joint
norm identity and inequality still leave excess over the split cap. -/
theorem joint_norm_split_margin :
    normProfile.Fits profile ∧ profile.FitsAfterInert (1/10) ∧
    2 * (profile.e - 1/10 - 0) - 7 * profile.z = 38/5 ∧
    profile.δ + 3*profile.d + normProfile.mixed 0 2 + normProfile.mixed 2 0 +
      normProfile.mixed 1 1 - (normProfile.vNorm + normProfile.hNorm + profile.steps) = 6/5 := by
  refine ⟨feasible_joint_norm, feasible_after_inert.1, by simpa using feasible_after_inert.2.1, ?_⟩
  norm_num [normProfile, profile, Budget.δ, Budget.steps, Axis.steps, Axis.product,
    Gap.stepSum, verticalAxis, horizontalAxis, shortVertical, longVertical, horizontal]

/-- The selected powers and the outside part share the same full-gap numerator
and the same gcd credit in the split-only specialization. -/
def Budget.SplitGapProjection (x : Budget) (inert b credit : ℚ) : Prop :=
  0 ≤ b ∧ b ≤ x.δ ∧ 0 ≤ credit ∧ credit ≤ min b (x.d + x.k) ∧
  x.e - inert = b - credit ∧
  x.v.rawSelected + x.h.rawSelected ≤ b ∧
  x.v.selectedGcd + x.h.selectedGcd ≤ credit ∧
  (b - (x.v.rawSelected + x.h.rawSelected)) -
      (credit - (x.v.selectedGcd + x.h.selectedGcd)) = x.eOutside - inert

theorem feasible_split_gap_projection :
    profile.SplitGapProjection (1/10) (93/10) 2 ∧
    93/10 - (profile.d + profile.k) - 7/2 = 46/15 := by
  norm_num [Budget.SplitGapProjection, profile, Budget.e, Budget.r, Budget.δ,
    Axis.product, verticalAxis, horizontalAxis, shortVertical, longVertical, horizontal, min_def]

#print axioms feasible_geometry
#print axioms feasible_credits
#print axioms feasible_cofactors
#print axioms exact_margins
#print axioms feasible_horizontal_norm_differences
#print axioms feasible_but_exceeds_targets
#print axioms cap_from_joint_selected_and_outside
#print axioms feasible_after_inert
#print axioms feasible_joint_norm
#print axioms joint_norm_split_margin
#print axioms feasible_split_gap_projection

end OMA.SemiMagicCubes.WholeSquareJointLogBudget
