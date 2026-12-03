import WholeSquareCoreRealApproximation
import CubeProgressions
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The finite-place factorization of the fixed-core tangent sections. -/
namespace OMA.SemiMagicCubes.WholeSquareCoreFiniteTangents

open scoped BigOperators

theorem tangent_cubic_factor {F : Type*} [CommRing F] {r x y : F}
    (curve : y^3-1 = r*(x^3-1)) :
    y^3-(r*x+1-r)^3 = (-r*(r-1))*(x-1)^2*((r+1)*x+2-r) := by
  linear_combination curve

/-- Exact factorization in the local ring of the diagonal cubic. -/
theorem tangent_factor {F : Type*} [CommRing F] {r x y : F}
    (curve : y^3-1 = r*(x^3-1)) :
    (y-(r*x+1-r))*(y^2+y*(r*x+1-r)+(r*x+1-r)^2) =
      (-r*(r-1))*(x-1)^2*((r+1)*x+2-r) := by
  calc
    _ = y^3-(r*x+1-r)^3 := by ring
    _ = _ := tangent_cubic_factor curve

/-- The nonzero homogeneous tangent chart contains just its contact
point and its residual point. -/
theorem tangent_zero_classification {F : Type*} [Field F] {r x y : F}
    (r₀ : r ≠ 0) (r₁ : r ≠ 1) (rd : r+1 ≠ 0)
    (curve : y^3-1 = r*(x^3-1)) (line : y-(r*x+1-r) = 0) :
    (x=1 ∧ y=1) ∨ (x=(r-2)/(r+1) ∧ y=(1-2*r)/(r+1)) := by
  by_cases hx : x=1
  · left
    refine ⟨hx,?_⟩
    rw [hx] at line
    linear_combination line
  · right
    have e := tangent_factor curve
    rw [line,zero_mul,eq_comm] at e
    have n : (-r*(r-1))*(x-1)^2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr r₀) (sub_ne_zero.mpr r₁))
        (pow_ne_zero _ (sub_ne_zero.mpr hx))
    have z := (mul_eq_zero.mp e).resolve_left n
    constructor
    · apply (eq_div_iff rd).mpr
      linear_combination z
    · apply (eq_div_iff rd).mpr
      linear_combination (r+1)*line+r*z

def phaseProduct {F : Type*} [CommRing F] (ζ x a b : F) :=
  (a*x+b)*(a*(ζ*x)+b)*(a*(ζ^2*x)+b)

private theorem cube_root {F : Type*} [CommRing F] {ζ : F} (h : ζ^2+ζ+1=0) :
    ζ^3=1 := by linear_combination (ζ-1)*h

theorem phaseProduct_eq {F : Type*} [CommRing F] {ζ : F} (h : ζ^2+ζ+1=0) (x a b : F) :
    phaseProduct ζ x a b = a^3*x^3+b^3 := by
  have hc := cube_root h
  have h₁ : ζ+ζ^2+ζ^3=0 := by rw [hc]; linear_combination h
  have h₂ : 1+ζ+ζ^2=0 := by linear_combination h
  calc
    _ = a^3*x^3*ζ^3+(a*x)^2*b*(ζ+ζ^2+ζ^3)+a*x*b^2*(1+ζ+ζ^2)+b^3 := by
      unfold phaseProduct
      ring
    _ = _ := by rw [h₁,h₂,hc]; ring

/-- The order-two mark and order-one residual account for the entire
nine-phase product. -/
theorem full_phase_product {F : Type*} [CommRing F] {ζ r x y : F}
    (hζ : ζ^2+ζ+1=0) (curve : y^3-1 = r*(x^3-1)) :
    let f (z : F) := phaseProduct ζ y 1 (-(r*z+1-r))
    f x * f (ζ*x) * f (ζ^2*x) =
      (-r*(r-1))^3*(x^3-1)^2*((r+1)^3*x^3+(2-r)^3) := by
  dsimp only
  have hc := cube_root hζ
  have hx₀ : (ζ*x)^3=x^3 := by rw [mul_pow,hc,one_mul]
  have hx₁ : (ζ^2*x)^3=x^3 := by rw [mul_pow,← pow_mul,pow_mul ζ 3 2,hc,one_pow,one_mul]
  have each (z : F) (ez : z^3=x^3) :
      phaseProduct ζ y 1 (-(r*z+1-r)) =
        (-r*(r-1))*(z-1)^2*((r+1)*z+2-r) := by
    calc
      _ = y^3-(r*z+1-r)^3 := by rw [phaseProduct_eq hζ]; ring
      _ = _ := tangent_cubic_factor (by rwa [ez])
  rw [each x rfl,each (ζ*x) hx₀,each (ζ^2*x) hx₁]
  have e₁ : (x-1)*(ζ*x-1)*(ζ^2*x-1) = x^3-1 := by
    have e := phaseProduct_eq hζ x 1 (-1)
    norm_num [phaseProduct,sub_eq_add_neg] at e ⊢
    exact e
  have e₂ : ((r+1)*x+2-r)*((r+1)*(ζ*x)+2-r)*((r+1)*(ζ^2*x)+2-r) =
      (r+1)^3*x^3+(2-r)^3 := by
    simpa [phaseProduct,sub_eq_add_neg,add_assoc] using phaseProduct_eq hζ x (r+1) (2-r)
  rw [← e₁,← e₂]
  ring

/-- A second positive anchor forbids the residual from hitting the
zero of the first affine coordinate. -/
theorem slope_ne_two {a b u v x y : ℚ}
    (vp : 0 < v) (xp : 0 < x) (distinct : x ≠ u)
    (anchor : v^3=a+b*u^3) (second : y^3=a+b*x^3) :
    b*u^3 ≠ 2*v^3 := by
  intro h
  have ap : (u*y)^3+(u*v)^3=2*(v*x)^3 := by
    rw [mul_pow,mul_pow,mul_pow]
    linear_combination u^3*second-u^3*anchor+(x^3-u^3)*h
  rcases CubeProgressions.rational_cube_progression.mp ap with ⟨_,e⟩|⟨e,_⟩
  · exact distinct (mul_left_cancel₀ vp.ne' (e.trans (mul_comm u v)))
  · exact (mul_pos vp xp).ne' e

/-- The exact valuation includes the scalar and quotient corrections
at the excluded primes. -/
theorem tangent_depth (p : ℕ) [Fact p.Prime] {r x y : ℚ}
    (curve : y^3-1=r*(x^3-1))
    (rn : -r*(r-1) ≠ 0) (xn : x-1 ≠ 0)
    (bn : (r+1)*x+2-r ≠ 0) :
    padicValRat p (y-(r*x+1-r)) =
      padicValRat p (-r*(r-1))+2*padicValRat p (x-1)+padicValRat p ((r+1)*x+2-r)-
        padicValRat p (y^2+y*(r*x+1-r)+(r*x+1-r)^2) := by
  let T := y-(r*x+1-r)
  let Q := y^2+y*(r*x+1-r)+(r*x+1-r)^2
  let B := (r+1)*x+2-r
  have f : T*Q=(-r*(r-1))*(x-1)^2*B := tangent_factor curve
  have nz : T*Q ≠ 0 := f ▸ mul_ne_zero (mul_ne_zero rn (pow_ne_zero _ xn)) bn
  have tn : T ≠ 0 := fun h => nz (by rw [h,zero_mul])
  have qn : Q ≠ 0 := fun h => nz (by rw [h,mul_zero])
  have v := congrArg (padicValRat p) f
  rw [padicValRat.mul tn qn, padicValRat.mul (mul_ne_zero rn (pow_ne_zero _ xn)) bn,
    padicValRat.mul rn (pow_ne_zero _ xn), padicValRat.pow] at v
  change padicValRat p T + padicValRat p Q =
    padicValRat p (-r*(r-1)) + 2 * padicValRat p (x-1) + padicValRat p B at v
  change padicValRat p T = _ + _ + padicValRat p B - padicValRat p Q
  linarith

/-- A phase-independent weighted contact uses the least phase weight.
Even before residual places are charged, nine phases cost at least
three times this weight and give only twice this weight at the mark. -/
theorem phase_weight_deficit {w : Fin 9 → ℚ} {m : ℚ} (lower : ∀ i, m ≤ w i) :
    2*m+m ≤ (∑ i, w i)/3 := by
  have h : (∑ i : Fin 9, m) ≤ ∑ i, w i := Finset.sum_le_sum (fun i _ => lower i)
  simp at h
  linarith

#print axioms tangent_factor
#print axioms tangent_zero_classification
#print axioms phaseProduct_eq
#print axioms full_phase_product
#print axioms slope_ne_two
#print axioms tangent_depth
#print axioms phase_weight_deficit

end OMA.SemiMagicCubes.WholeSquareCoreFiniteTangents
