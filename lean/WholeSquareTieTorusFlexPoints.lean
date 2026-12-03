import Mathlib

/-! The flexes and Cayley function of the split curve used by the tie locus. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTorusFlexPoints

open WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing
open scoped Classical nonZeroDivisors

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

abbrev curve : WeierstrassCurve K := ⟨0,0,0,0,1⟩
abbrev E := (curve K).toAffine
abbrev Pt := (E K).Point

private theorem disc_ne_zero : (E K).Δ ≠ 0 := by
  norm_num [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

omit [CharZero K] in
theorem equation_iff (X Y : K) : (E K).Equation X Y ↔ Y^2 = X^3+1 := by
  rw [Affine.equation_iff]
  change Y^2+0*X*Y+0*Y = X^3+0*X^2+0*X+1 ↔ _
  simp

private theorem nonsingular_of {X Y : K} (h : Y^2=X^3+1) : (E K).Nonsingular X Y :=
  (equation_iff_nonsingular_of_Δ_ne_zero (disc_ne_zero K)).mp ((equation_iff K X Y).mpr h)

omit [CharZero K] in
private theorem neg_y (X Y : K) : (E K).negY X Y = -Y := by
  change -Y-0*X-0 = -Y
  simp

private theorem flex_nonsingular {y : K} (hy : y^2=1) : (E K).Nonsingular 0 y :=
  nonsingular_of K (by simpa using hy)

def A : Pt K := .some 0 1 (flex_nonsingular K (by simp))

private theorem flex_neg {y : K} (hy : y^2=1) : y ≠ (E K).negY 0 y := by
  rw [neg_y]
  intro eq
  have e : y=0 := by linear_combination eq / 2
  simp [e] at hy

private theorem flex_slope {y : K} (hy : y^2=1) : (E K).slope 0 0 y y = 0 := by
  rw [slope_of_Y_ne rfl (flex_neg K hy)]
  change (3*0^2+2*0*0+0-0*y)/(y-(E K).negY 0 y) = 0
  simp

omit [CharZero K] in
private theorem flex_addX : (E K).addX 0 0 0 = 0 := by
  change (0:K)^2+0*0-0-0-0 = 0
  simp

omit [CharZero K] in
private theorem flex_addY (y : K) : (E K).addY 0 0 y 0 = -y := by
  rw [Affine.addY,neg_y,Affine.negAddY,flex_addX]
  simp

private theorem A_ne_zero : A K ≠ 0 := Point.some_ne_zero _

theorem double_A : A K + A K = -(A K) := by
  unfold A
  rw [Point.add_self_of_Y_ne (flex_neg K (by simp : (1:K)^2=1)),Point.neg_some]
  simp only [flex_slope K (by simp : (1:K)^2=1),flex_addX,flex_addY,neg_y]

theorem three_nsmul_A : (3:ℕ) • A K = 0 := by
  rw [show (3:ℕ)=2+1 from rfl, succ_nsmul,two_nsmul,double_A,neg_add_cancel]

theorem order_A : addOrderOf (A K) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact addOrderOf_eq_prime (three_nsmul_A K) (A_ne_zero K)

def markedPoint (x z : K) (hz : z^2=1-x^3) : Pt K :=
  .some (-x) z (nonsingular_of K (by linear_combination hz))

private theorem plus_flex_rep {x z y : K} (xn : x≠0) (hz : z^2=1-x^3) (hy : y^2=1) :
    (markedPoint K x z hz + Point.some 0 y (flex_nonsingular K hy)).xRep =
      ![((z-y)/x)^2+x,1] := by
  have nx : -x≠(0:K) := neg_ne_zero.mpr xn
  rw [markedPoint,Point.add_of_X_ne nx,Point.xRep_some,slope_of_X_ne nx]
  apply congrArg (fun t : K => ![t,(1:K)])
  rw [sub_zero]
  change ((z-y)/(-x))^2+0*((z-y)/(-x))-0-(-x)-0 = ((z-y)/x)^2+x
  rw [div_neg,pow_two,pow_two,neg_mul_neg]
  ring

/-- The two actual sums are affine and have the indicated Weierstrass abscissae. -/
theorem translated_xRep {x z : K} (xn : x≠0) (hz : z^2=1-x^3) :
    (markedPoint K x z hz + A K).xRep = ![2*(1-z)/x^2,1] ∧
    (markedPoint K x z hz - A K).xRep = ![2*(1+z)/x^2,1] := by
  constructor
  · change (markedPoint K x z hz + Point.some 0 1 (flex_nonsingular K (by simp))).xRep = _
    rw [plus_flex_rep K xn hz (by simp : (1:K)^2=1)]
    apply congrArg (fun t : K => ![t,(1:K)])
    field_simp [xn]
    linear_combination hz
  · have negA : -(A K) = Point.some 0 (-1) (flex_nonsingular K (by simp)) := by
      rw [A,Point.neg_some]
      rw [Point.some.injEq]
      exact ⟨rfl,neg_y K 0 1⟩
    rw [sub_eq_add_neg,negA]
    rw [plus_flex_rep K xn hz (by simp : (-1:K)^2=1)]
    apply congrArg (fun t : K => ![t,(1:K)])
    field_simp [xn]
    linear_combination (norm := ring) hz

/-- In the tie chart the abscissa is `x=-X`. The field may be complex. -/
theorem translated_tie_sum {x z : K} (xn : x≠0) (hz : z^2=1-x^3) :
    -((markedPoint K x z hz + A K).xRep 0) - ((markedPoint K x z hz - A K).xRep 0) =
      -4/x^2 := by
  obtain ⟨left,right⟩ := translated_xRep K xn hz
  rw [left,right]
  change -(2*(1-z)/x^2)-(2*(1+z)/x^2) = -4/x^2
  ring

theorem complex_translated_tie_sum {x z : ℂ} (xn : x≠0) (hz : z^2=1-x^3) :
    -((markedPoint ℂ x z hz + A ℂ).xRep 0) - ((markedPoint ℂ x z hz - A ℂ).xRep 0) =
      -4/x^2 := translated_tie_sum ℂ xn hz

abbrev R := (E K).CoordinateRing
abbrev F := (E K).FunctionField
abbrev FI := FractionalIdeal (R K)⁰ (F K)

def flexIdeal (y : K) : Ideal (R K) := XYIdeal (E K) 0 (Polynomial.C y)

omit [CharZero K] in
theorem flexIdeal_maximal {y : K} (hy : y^2=1) : (flexIdeal K y).IsMaximal := by
  have eq := (equation_iff K 0 y).2 (by simpa using hy)
  have ev : (((E K).polynomial.eval (Polynomial.C y)).eval 0)=0 := by
    simpa [Affine.Equation,Polynomial.evalEval] using eq
  apply (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).2
  exact (quotientXYIdealEquiv ev).toRingEquiv.isField (Field.toIsField K)

private theorem flexIdeal_unit {y : K} (hy : y^2=1) : IsUnit (flexIdeal K y : FI K) :=
  ⟨XYIdeal' (flex_nonsingular K hy),rfl⟩

/-- The affine tangent ideal is exactly the cube of the flex's maximal ideal. -/
theorem ordinate_ideal_cube {y : K} (hy : y^2=1) :
    YIdeal (E K) (Polynomial.C y) = flexIdeal K y ^ 3 := by
  let I := flexIdeal K y
  let J := flexIdeal K (-y)
  let L := YIdeal (E K) (Polynomial.C y)
  have h := flex_nonsingular K hy
  have inv : J*I = XIdeal (E K) 0 := by
    simpa only [flexIdeal,J,I,neg_y] using XYIdeal_neg_mul h
  have tangent : XIdeal (E K) 0*(I*I) = L*J := by
    have H := XYIdeal_mul_XYIdeal h.1 h.1
      (fun p : (0:K)=0 ∧ y=(E K).negY 0 y => flex_neg K hy p.2)
    simpa only [flex_slope K hy,flex_addX,flex_addY,Affine.linePolynomial,Polynomial.C_0,
      zero_mul,zero_add,L,I,J,flexIdeal] using H
  have eq : I^3 * J = L * J := by
    rw [← tangent,← inv]
    simp only [pow_succ,pow_zero,one_mul]
    ac_rfl
  have fj : IsUnit (J : FI K) := flexIdeal_unit K (by simpa using hy)
  have eqF : (I^3 : Ideal (R K)) = L := by
    apply FractionalIdeal.coeIdeal_inj (K:=F K) |>.mp
    apply fj.mul_right_cancel
    simpa only [FractionalIdeal.coeIdeal_mul] using congrArg (fun U : Ideal (R K) => (U : FI K)) eq
  exact eqF.symm

/-- The multiplicity three is exact, since every successive flex-ideal power is strict. -/
theorem flexIdeal_power_strict {y : K} (hy : y^2=1) (n : ℕ) :
    flexIdeal K y ^ (n+1) < flexIdeal K y ^ n := by
  let I := flexIdeal K y
  let J : FI K := I
  show I^(n+1)<I^n
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (by omega)) ?_
  intro he
  have hJ : J^(n+1) = J^n := by
    simpa only [FractionalIdeal.coeIdeal_pow,J] using congrArg (fun U : Ideal (R K) => (U : FI K)) he
  have unit : IsUnit J := flexIdeal_unit K hy
  have eq : J = 1 := by
    apply (unit.pow n).mul_right_cancel
    simpa only [one_mul,pow_succ'] using hJ
  have top : I = ⊤ := by
    apply FractionalIdeal.coeIdeal_inj (K:=F K) |>.mp
    simpa only [FractionalIdeal.coeIdeal_top,J] using eq
  exact (flexIdeal_maximal K hy).ne_top top

theorem ordinate_multiplicity {y : K} (hy : y^2=1) :
    YClass (E K) (Polynomial.C y) ∈ flexIdeal K y ^ 3 ∧
    YClass (E K) (Polynomial.C y) ∉ flexIdeal K y ^ 4 := by
  have eq := ordinate_ideal_cube K hy
  refine ⟨eq ▸ Ideal.mem_span_singleton_self _,fun h => ?_⟩
  have le : YIdeal (E K) (Polynomial.C y) ≤ flexIdeal K y ^ 4 :=
    (Ideal.span_singleton_le_iff_mem _).mpr h
  exact (not_le_of_gt (flexIdeal_power_strict K hy 3)) (eq ▸ le)

open scoped Polynomial.Bivariate in
omit [CharZero K] in
theorem coordinate_factor :
    (-YClass (E K) (Polynomial.C 1)) * YClass (E K) (Polynomial.C (-1)) =
      (-XClass (E K) 0)^3 := by
  rw [YClass,YClass,XClass,Polynomial.C_0,sub_zero (Polynomial.X : Polynomial K),
    ← map_neg,← map_neg,← map_mul,← map_pow]
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨-1,?_⟩
  simp [Affine.polynomial]
  ring

open scoped Polynomial.Bivariate in
theorem flex_ideals_distinct : flexIdeal K (-1) ≠ flexIdeal K 1 := by
  intro eq
  let I := flexIdeal K 1
  have minus : YClass (E K) (Polynomial.C (-1)) ∈ I := by
    change YClass (E K) (Polynomial.C (-1)) ∈ flexIdeal K 1
    rw [← eq]
    exact Ideal.subset_span (by simp)
  have plus : YClass (E K) (Polynomial.C 1) ∈ I := Ideal.subset_span (by simp)
  have diff : YClass (E K) (Polynomial.C (-1)) - YClass (E K) (Polynomial.C 1) = (2 : R K) := by
    rw [YClass,YClass,← map_sub,← map_ofNat (CoordinateRing.mk (E K))]
    congr 1
    simp
    ring
  have twoMem : (2 : R K) ∈ I := diff ▸ I.sub_mem minus plus
  have twoUnit : IsUnit (2 : R K) := by
    rw [← map_ofNat (algebraMap K (R K))]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2:K)≠0)).map (algebraMap K (R K))
  exact (flexIdeal_maximal K (by simp : (1:K)^2=1)).ne_top (I.eq_top_of_isUnit_mem twoMem twoUnit)

/-- Actual order three in the local ring at the flex. -/
theorem local_ordinate_multiplicity {y : K} (hy : y^2=1) (S : Type*)
    [CommRing S] [Algebra (R K) S] [IsLocalRing S]
    [(flexIdeal K y).IsPrime] [IsLocalization.AtPrime S (flexIdeal K y)] :
    algebraMap (R K) S (YClass (E K) (Polynomial.C y)) ∈ IsLocalRing.maximalIdeal S ^ 3 ∧
    algebraMap (R K) S (YClass (E K) (Polynomial.C y)) ∉ IsLocalRing.maximalIdeal S ^ 4 := by
  let : (flexIdeal K y).IsMaximal := flexIdeal_maximal K hy
  change YClass (E K) (Polynomial.C y) ∈ (IsLocalRing.maximalIdeal S ^ 3).under (R K) ∧
    YClass (E K) (Polynomial.C y) ∉ (IsLocalRing.maximalIdeal S ^ 4).under (R K)
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow (flexIdeal K y) S,
    IsLocalization.AtPrime.under_maximalIdeal_pow (flexIdeal K y) S]
  exact ordinate_multiplicity K hy

/-- The ordinate difference is a unit at every other affine prime. -/
theorem local_ordinate_unit {y : K} (hy : y^2=1) (J : Ideal (R K)) [J.IsPrime]
    (ne : J ≠ flexIdeal K y) (S : Type*) [CommRing S] [Algebra (R K) S]
    [IsLocalization.AtPrime S J] : IsUnit (algebraMap (R K) S (YClass (E K) (Polynomial.C y))) := by
  apply (IsLocalization.AtPrime.isUnit_to_map_iff S J _).mpr
  intro hm
  have le : flexIdeal K y ^ 3 ≤ J := by
    rw [← ordinate_ideal_cube K hy]
    exact (Ideal.span_singleton_le_iff_mem J).mpr hm
  have sub : flexIdeal K y ≤ J := fun _ h => ‹J.IsPrime›.mem_of_pow_mem 3 (le (Ideal.pow_mem_pow h 3))
  exact ne ((flexIdeal_maximal K hy).eq_of_le ‹J.IsPrime›.ne_top sub).symm

def cayley : F K := algebraMap (R K) (F K) (YClass (E K) (Polynomial.C (-1))) /
  (-algebraMap (R K) (F K) (YClass (E K) (Polynomial.C 1)))

/-- In the actual Weierstrass function field, the Cayley function generates
the quotient of the two indicated prime ideal cubes. -/
theorem cayley_affine_divisor : FractionalIdeal.spanSingleton (R K)⁰ (cayley K) =
    (flexIdeal K (-1) : FI K)^3 / (flexIdeal K 1 : FI K)^3 := by
  have span (y : K) (hy : y^2=1) :
      FractionalIdeal.spanSingleton (R K)⁰ (algebraMap (R K) (F K) (YClass (E K) (Polynomial.C y))) =
        (flexIdeal K y : FI K)^3 := by
    rw [← FractionalIdeal.coeIdeal_pow,← ordinate_ideal_cube K hy]
    exact (FractionalIdeal.coeIdeal_span_singleton _).symm
  have neg_span : FractionalIdeal.spanSingleton (R K)⁰
        (-algebraMap (R K) (F K) (YClass (E K) (Polynomial.C 1))) =
      (flexIdeal K 1 : FI K)^3 := by
    rw [← map_neg,← FractionalIdeal.coeIdeal_span_singleton,Ideal.span_singleton_neg,
      FractionalIdeal.coeIdeal_span_singleton,span 1 (by simp)]
  rw [cayley,← FractionalIdeal.spanSingleton_div_spanSingleton,span (-1) (by simp),neg_span]

/-- The projective numerator and denominator have no common zero on the curve. -/
theorem cayley_no_basepoint {X Y Z : K} (h : Y^2*Z=X^3+Z^3)
    (nonzero : ¬ (X=0 ∧ Y=0 ∧ Z=0)) : ¬ (Z+Y=0 ∧ Z-Y=0) := by
  rintro ⟨num,den⟩
  have zy : Z = 0 := by linear_combination (num+den)/2
  have yy : Y = 0 := by linear_combination (num-den)/2
  have xx : X^3=0 := by simpa [zy] using h.symm
  exact nonzero ⟨by by_contra xnz; exact (pow_ne_zero 3 xnz) xx,yy,zy⟩

/-- At the point in the chart `Y ≠ 0` with `Z/Y=0`, the numerator and
denominator of `(Z/Y+1)/(Z/Y-1)` are both local units. -/
theorem infinity_chart_units {S : Type*} [CommRing S] [IsLocalRing S] {v : S}
    (hv : v ∈ IsLocalRing.maximalIdeal S) : IsUnit (v+1) ∧ IsUnit (v-1) := by
  let M := IsLocalRing.maximalIdeal S
  change v∈M at hv
  constructor
  · apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one (by simpa using M.sub_mem h hv)
  · apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one (by simpa using M.sub_mem hv h)

omit [CharZero K] in
theorem infinity_value {Y : K} (hy : Y≠0) : (0+Y)/(0-Y) = -1 := by
  rw [zero_add,zero_sub,div_neg,div_self hy]

#print axioms order_A
#print axioms translated_xRep
#print axioms complex_translated_tie_sum
#print axioms flexIdeal_maximal
#print axioms ordinate_ideal_cube
#print axioms flexIdeal_power_strict
#print axioms ordinate_multiplicity
#print axioms coordinate_factor
#print axioms flex_ideals_distinct
#print axioms local_ordinate_multiplicity
#print axioms local_ordinate_unit
#print axioms cayley_affine_divisor
#print axioms cayley_no_basepoint
#print axioms infinity_chart_units
#print axioms infinity_value

end
end OMA.SemiMagicCubes.WholeSquareTieTorusFlexPoints
