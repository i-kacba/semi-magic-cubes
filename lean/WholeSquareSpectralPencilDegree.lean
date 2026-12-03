import WholeSquareSpectralFunctionField

/-! The two rectangle pencils recover a bound for the full root degree
from the map degrees on one spectral card. The curve-height and
Riemann–Hurwitz inputs are explicit inequalities. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralPencilDegree

open scoped BigOperators

theorem spectral_cube_ratio {K : Type*} [Field K] {x z b : K}
    (h : (1-x^3)*(z^2-1)=b-1) (hz : 1-z^2 ≠ 0) :
    x^3=(b-z^2)/(1-z^2) := by
  apply (eq_div_iff hz).mpr
  linear_combination h

/-- The two bidegree presentations of the spectral equation give
both affine-coordinate degree bounds, including constant coordinates. -/
theorem sharp_coordinate_balance (g x z m : ℤ)
    (squared : 2*z≤3*x+m) (cubed : 3*x≤2*z+m)
    (xBound : x≤3*(2*g-2)+22*m) :
    |2*z-3*x| ≤ m ∧ 2*z≤9*(2*g-2)+67*m := by
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩

theorem rectangle_pencil {K : Type*} [Field K] {a b w : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : w^3+1=a^3+b^3) :
    (1-(a⁻¹)^3)*(1-(b⁻¹)^3)=1-(w/(a*b))^3 := by
  field_simp [ha, hb]
  linear_combination h

/-- In the affine chart the only potentially singular pencil values
are 0 and 1. -/
theorem affine_jacobian {K : Type*} [Field K] [CharZero K] {u v L : K}
    (L0 : L ≠ 0) (L1 : L ≠ 1) (h : (1-u^3)*(1-v^3)=L) :
    -3*u^2*(1-v^3) ≠ 0 ∨ -3*v^2*(1-u^3) ≠ 0 := by
  have nz : (1-u^3)*(1-v^3) ≠ 0 := by rwa [h]
  have factors := mul_ne_zero_iff.mp nz
  by_contra! hsing
  have u0 : u = 0 := by
    by_contra hu
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) factors.2 hsing.1
  have v0 : v = 0 := by
    by_contra hv
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hv)) factors.1 hsing.2
  exact L1 (by simpa [u0, v0] using h.symm)

/-- At an exterior infinity section the finite coordinate is a cube
root of unity and its partial derivative is nonzero. -/
theorem infinity_jacobian {K : Type*} [Field K] [CharZero K] {v : K}
    (h : v^3=1) : 3*v^2 ≠ 0 := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp at h
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv)

theorem moving_pencil_transfer (g gImage e n d dImage m K : ℤ)
    (ep : 0 < e) (degree : d=e*dImage) (parameter : m=e*n)
    (height : dImage≤7*(2*gImage-2)+K*n)
    (hurwitz : e*(2*gImage-2)≤2*g-2) :
    d≤7*(2*g-2)+K*m := by
  calc
    d = e*dImage := degree
    _ ≤ e*(7*(2*gImage-2)+K*n) := mul_le_mul_of_nonneg_left height ep.le
    _ = 7*(e*(2*gImage-2))+K*m := by rw [parameter]; ring
    _ ≤ 7*(2*g-2)+K*m := by linarith

theorem constant_pencil_degree (g e du dv : ℤ)
    (hx : du=3*e) (hy : dv=3*e) (hurwitz : 6*e≤2*g-2) :
    du+dv≤2*g-2 := by omega

theorem explicit_height_constants (g n spectral pencil : ℤ)
    (hs : spectral+n≤3*(2*g-2)+27*n-4*n)
    (hp : pencil+n≤7*(2*g-2)+63*n-14*n) :
    spectral≤3*(2*g-2)+22*n ∧ pencil≤7*(2*g-2)+48*n := by omega

/-- The four axial coordinates already contain the maximal pole order
at every place. The other coordinates supply no further poles. -/
theorem whole_degree_le_axial {P : Type*} (places : Finset P)
    (u v w z total : P → ℤ)
    (nonnegative : ∀ p ∈ places, 0≤u p ∧ 0≤v p ∧ 0≤w p ∧ 0≤z p)
    (localBound : ∀ p ∈ places, total p ≤ max (max (u p) (v p)) (max (w p) (z p))) :
    (∑ p ∈ places, total p) ≤
      (∑ p ∈ places, u p)+(∑ p ∈ places, v p)+
      (∑ p ∈ places, w p)+(∑ p ∈ places, z p) := by
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hu, hv, hw, hz⟩ := nonnegative p hp
  exact (localBound p hp).trans (by omega)

/-- Combine both anchored pencils with the two coordinate bounds on
the same moving spectral card. -/
theorem full_degree_bound (G m d x₁ x₂ a₁ a₂ K₂ K₄ : ℤ)
    (K4 : 0≤K₄) (degree : d≤a₁+a₂)
    (spectral₁ : x₁≤3*G+K₂*m) (spectral₂ : x₂≤3*G+K₂*m)
    (pencil₁ : a₁≤7*G+3*K₄*x₁) (pencil₂ : a₂≤7*G+3*K₄*x₂) :
    d≤(14+18*K₄)*G+6*K₄*K₂*m := by
  have x := mul_le_mul_of_nonneg_left (add_le_add spectral₁ spectral₂)
    (show 0≤3*K₄ by positivity)
  linarith only [degree, pencil₁, pencil₂, x]

/-- On a rational normalization, a moving pencil is needed if the
projective grid moves. The other pencil may be constant. -/
theorem rational_degree_lower (m d x₁ x₂ a₁ a₂ K₂ K₄ : ℤ)
    (K4 : 0≤K₄) (degree : d≤a₁+a₂)
    (spectral₁ : x₁+6≤K₂*m) (spectral₂ : x₂+6≤K₂*m)
    (moving : a₁+14≤3*K₄*x₁) (other : a₂≤3*K₄*x₂) :
    d+14+36*K₄≤6*K₄*K₂*m := by
  have x := mul_le_mul_of_nonneg_left (add_le_add spectral₁ spectral₂)
    (show 0≤3*K₄ by positivity)
  linarith only [degree, moving, other, x]

theorem full_degree_explicit (G m d x₁ x₂ a₁ a₂ : ℤ)
    (degree : d≤a₁+a₂)
    (spectral₁ : x₁≤3*G+22*m) (spectral₂ : x₂≤3*G+22*m)
    (pencil₁ : a₁≤7*G+144*x₁) (pencil₂ : a₂≤7*G+144*x₂) :
    d≤878*G+6336*m := by
  have h := full_degree_bound G m d x₁ x₂ a₁ a₂ 22 48 (by norm_num) degree
    spectral₁ spectral₂ pencil₁ pencil₂
  norm_num at h
  exact h

theorem rational_degree_explicit (m d x₁ x₂ a₁ a₂ : ℤ)
    (degree : d≤a₁+a₂)
    (spectral₁ : x₁+6≤22*m) (spectral₂ : x₂+6≤22*m)
    (moving : a₁+14≤144*x₁) (other : a₂≤144*x₂) :
    d+1742≤6336*m := by
  have h := rational_degree_lower m d x₁ x₂ a₁ a₂ 22 48 (by norm_num) degree
    spectral₁ spectral₂ moving other
  omega

#print axioms spectral_cube_ratio
#print axioms sharp_coordinate_balance
#print axioms rectangle_pencil
#print axioms affine_jacobian
#print axioms infinity_jacobian
#print axioms moving_pencil_transfer
#print axioms constant_pencil_degree
#print axioms explicit_height_constants
#print axioms whole_degree_le_axial
#print axioms full_degree_bound
#print axioms rational_degree_lower
#print axioms full_degree_explicit
#print axioms rational_degree_explicit

end OMA.SemiMagicCubes.WholeSquareSpectralPencilDegree
