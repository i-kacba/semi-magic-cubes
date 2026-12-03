import Mathlib

/-! Numerical Riemann--Hurwitz bounds for the spectral incidence. The
geometric ramification and height comparisons are explicit hypotheses. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralFunctionField

open scoped BigOperators

theorem hyperelliptic_form {K : Type*} [CommRing K] {x z R : K}
    (h : (1-x^3)*(z^2-1)=R) :
    ((1-x^3)*z)^2=(1-x^3)*(1+R-x^3) := by
  linear_combination (1-x^3)*h

theorem centered_ratio {K : Type*} [Field K] {x z b : K}
    (h : (1-x^3)*(z^2-1)=b-1) (xn : 1-x^3≠0) :
    z^2=(b-x^3)/(1-x^3) := by
  apply (eq_div_iff xn).mpr
  linear_combination h

/-- Degree bounds when the fixed genus-two map is nonconstant. -/
theorem fixed_curve_degrees (g e dx dz : ℤ)
    (ep : 0<e) (hx : dx=2*e) (hz : dz=3*e)
    (hurwitz : 2*e≤2*g-2) :
    2≤g ∧ dx≤2*g-2 ∧ dz≤3*(g-1) := by omega

/-- Once all scores are constant a nonconstant curve factors through the
genus-82 fiber. The pullback degree is at least one. -/
theorem fixed_scores_genus (g e : ℤ) (ep : 0<e) (hurwitz : 162*e≤2*g-2) :
    82≤g := by omega

/-- Every pole of the first map contributes its forced lower bound to the
ramification of the second, allowing poles of rho as a correction. -/
theorem opposite_contact_budget {J : Type*} (poles : Finset J)
    (poleOrder rhoOrder : J → ℤ) (w d m g d' : ℤ)
    (positive : ∀ i ∈ poles, 0<poleOrder i)
    (degree : ∑ i ∈ poles, poleOrder i=d)
    (rhoPoleBudget : -m≤∑ i ∈ poles, rhoOrder i)
    (hurwitz : ∑ i ∈ poles, max 0 (w*poleOrder i+rhoOrder i-1) ≤ 2*d'+2*g-2) :
    (w-1)*d-m≤2*d'+2*g-2 := by
  have count : (poles.card:ℤ)≤d := by
    have ones : (∑ _ ∈ poles, (1:ℤ)) = (poles.card:ℤ) := by simp
    rw [←degree,←ones]
    exact Finset.sum_le_sum (fun i hi => by have := positive i hi; omega)
  have lower : (∑ i ∈ poles, (w*poleOrder i+rhoOrder i-1)) ≤ 2*d'+2*g-2 :=
    (Finset.sum_le_sum (fun _ _ => le_max_right _ _)).trans hurwitz
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,degree,
    Finset.sum_const,nsmul_eq_mul,mul_one] at lower
  linear_combination lower + count + rhoPoleBudget

/-- Tan's normalized height on the fixed family transfers to total
degrees on any curve mapping to the spectral image. -/
theorem moving_height_transfer (g gImage e n dx dxImage m K : ℤ)
    (ep : 0<e) (dxEq : dx=e*dxImage) (mEq : m=e*n)
    (height : dxImage≤3*(2*gImage-2)+K*n)
    (hurwitz : e*(2*gImage-2)≤2*g-2) :
    dx≤3*(2*g-2)+K*m := by
  have bound := mul_le_mul_of_nonneg_left height ep.le
  rw [←dxEq] at bound
  calc
    dx ≤ e*(3*(2*gImage-2)+K*n) := bound
    _ = 3*(e*(2*gImage-2))+K*m := by rw [mEq]; ring
    _ ≤ 3*(2*g-2)+K*m := by linarith

theorem rational_moving_lower (dx m K : ℤ) (d : 0≤dx)
    (bound : dx≤ -6+K*m) : 6≤K*m ∧ (dx+6≤K*m) := by omega

#print axioms hyperelliptic_form
#print axioms centered_ratio
#print axioms fixed_curve_degrees
#print axioms fixed_scores_genus
#print axioms opposite_contact_budget
#print axioms moving_height_transfer
#print axioms rational_moving_lower

end OMA.SemiMagicCubes.WholeSquareSpectralFunctionField
