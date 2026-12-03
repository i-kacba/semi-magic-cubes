import WholeSquareCyclotomicRectangleProduct

/-! The two isogeny tests for the point marked by a cyclotomic level. -/

namespace OMA.SemiMagicCubes.WholeSquareCyclotomicDivisibility

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareAnyRectangleProduct (hit finite_levels)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)

theorem gaussian_norm {K : Type*} [CommRing K] {i : K} (hi : i^2 = -1)
    (a b : K) :
    (a^6-b^6+i*(a*b)^3)*(a^6-b^6-i*(a*b)^3) = a^12-a^6*b^6+b^12 := by
  linear_combination -((a*b)^6)*hi

theorem gaussian_no_common_zero {K : Type*} [Field K] {i a b : K}
    (hi : i ≠ 0) (two : (2 : K) ≠ 0) (primitive : ¬ (a=0 ∧ b=0)) :
    ¬ (a^6-b^6+i*(a*b)^3=0 ∧ a^6-b^6-i*(a*b)^3=0) := by
  rintro ⟨hl, hr⟩
  have e : (2*i)*(a*b)^3=0 := by linear_combination hl-hr
  have ab : a*b=0 := by
    by_contra h
    exact (mul_ne_zero (mul_ne_zero two hi) (pow_ne_zero 3 h)) e
  rcases mul_eq_zero.mp ab with ha|hb
  · have eq : b^6=0 := by simpa [ha] using hl
    exact primitive ⟨ha, by by_contra h; exact (pow_ne_zero 6 h) eq⟩
  · have eq : a^6=0 := by simpa [hb] using hl
    exact primitive ⟨by by_contra h; exact (pow_ne_zero 6 h) eq, hb⟩

/-- A nonzero valuation digit survives removal of a cube denominator. -/
theorem three_digit {e j k : ℤ} (he : e=1 ∨ e=2) :
    e+3*j ≠ 3*k := by omega

theorem mark_three_chart {K : Type*} [Field K] (i a b d : K)
    (an : a≠0) (bn : b≠0) :
    d*((a/b)^3-(b/a)^3)+i*d =
      d*(a^6-b^6+i*(a*b)^3)/(a*b)^3 := by
  field_simp [an,bn]

/-- On the dual 3-isogeny image the Gaussian coordinate is a cube.
The source is y²=x³+27d² and the target is y²=x³−d². -/
theorem dual_isogeny_cube {K : Type*} [Field K] [CharZero K]
    {i d U W : K} (hi : i^2 = -1) (un : U≠0) (h : W^2=U^3+27*d^2) :
    W*(U^3-216*d^2)/(27*U^3)+i*d=((W+9*i*d)/(3*U))^3 := by
  have cube : (W+9*i*d)^3=W*(U^3-216*d^2)+27*i*d*U^3 := by
    linear_combination (W+27*i*d)*h+(243*W*d^2+729*i*d^3)*hi
  rw [div_pow,cube]
  field_simp [un]
  ring

def levelOrdinate (q : ℚ) : ℚ := q^3-(q⁻¹)^3
def doubledOrdinate (t : ℚ) : ℚ := (t^4-18*t^2-27)/(8*t^3)

theorem doubling_charts {d x t : ℚ} (tn : t≠0) (h : t^2=d*x^3-1) :
    let X := 9*d*x^4/(4*t^2)-2*x
    let Y := (3*d*x^2/(2*t))*(x-X)-t
    X=x*(t^2+9)/(4*t^2) ∧ Y=doubledOrdinate t := by
  dsimp only
  have x₂ : 9*d*x^4/(4*t^2)-2*x=x*(t^2+9)/(4*t^2) := by
    field_simp [tn]
    linear_combination 9*x*h.symm
  refine ⟨x₂,?_⟩
  rw [x₂]
  unfold doubledOrdinate
  field_simp [tn]
  linear_combination (72*t^2-216)*h.symm

theorem doubling_norm {t : ℚ} (tn : t≠0) :
    (doubledOrdinate t)^2+1=(t^2+1)*(t^2+9)^3/(64*t^6) := by
  unfold doubledOrdinate
  field_simp [tn]
  ring

theorem recover_half {d x t : ℚ} (tn : t≠0)
    (h : (doubledOrdinate t)^2=d*x^3-1) :
    t^2=d*(4*t^2*x/(t^2+9))^3-1 := by
  have e := doubling_norm tn
  rw [h] at e
  have m : t^2+9≠0 := (by positivity : 0<t^2+9).ne'
  field_simp [tn] at e
  field_simp [m]
  linear_combination -e

theorem doubling_derivative_numerator {K : Type*} [CommRing K] (t : K) :
    t*(4*t^3-36*t)-3*(t^4-18*t^2-27)=(t^2+9)^2 := by ring

theorem level_derivative_numerator {K : Type*} [CommRing K] (q : K) :
    q*(6*q^5)-3*(q^6-1)=3*(q^6+1) := by ring

theorem half_kummer_norm {K : Type*} [CommRing K] {a b T : K}
    (h : T^3=a^12-a^6*b^6+b^12) :
    (T-(a*b)^2)*(T^2+T*(a*b)^2+(a*b)^4)=(a^6-b^6)^2 := by
  linear_combination h

def halfLevels : Set ℚ :=
  {q | q≠0 ∧ ∃ t : ℚ, t≠0 ∧ levelOrdinate q=doubledOrdinate t}

def halfReadings : Set ℚ := {q | ∃ k : ℕ, q^(3^k) ∈ halfLevels}

theorem finite_halving_readings (H : halfLevels.Finite) : halfReadings.Finite := by
  apply (H.biUnion fun w _ => WholeSquareCyclotomicRectangleProduct.variable_powers w).subset
  rintro q ⟨k,h⟩
  exact Set.mem_iUnion₂.mpr ⟨q^(3^k),h,3^k,by positivity,rfl⟩

theorem finite_halving_grids (F : SmoothSexticFiniteness) (H : halfLevels.Finite) :
    {g∈candidates | hit halfReadings g}.Finite := finite_levels F (finite_halving_readings H)

#print axioms gaussian_norm
#print axioms gaussian_no_common_zero
#print axioms three_digit
#print axioms mark_three_chart
#print axioms dual_isogeny_cube
#print axioms doubling_charts
#print axioms doubling_norm
#print axioms recover_half
#print axioms doubling_derivative_numerator
#print axioms level_derivative_numerator
#print axioms half_kummer_norm
#print axioms finite_halving_readings
#print axioms finite_halving_grids

end OMA.SemiMagicCubes.WholeSquareCyclotomicDivisibility
