import WholeSquarePencilOrdinateHeight

/-! Exact cross coupling of the two systems of Heron points. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPencilCoupling

def pencil {K : Type*} [CommRing K] (S E₂ E₃ t : K) :=
  S*t^2-E₂*t+E₃

theorem signed_ordinate_bridge (S E₂ E₃ p q : ℚ) (sp : S ≠ 0) (pq : p ≠ q) :
    4*(S*(p-q)-(pencil S E₂ E₃ p+pencil S E₂ E₃ q)/(p-q)) =
    (16*(E₂^2-4*S*E₃)-16*(2*S*p-E₂)*(2*S*q-E₂))/
      (4*(2*S*p-E₂)-4*(2*S*q-E₂)) := by
  rw [show 4*(2*S*p-E₂)-4*(2*S*q-E₂) = 8*S*(p-q) by ring]
  unfold pencil
  field_simp [sp,sub_ne_zero.mpr pq]
  ring

theorem cross_abscissa_product {K : Type*} [CommRing K] (α R C P z : K)
    (arms : R*C=P*z^2) :
    (4*α*R)*(4*α*C)=(4*P)*(4*α^2*z^2) := by
  linear_combination 16*α^2*arms

theorem cross_ordinate_square {K : Type*} [CommRing K] (A Y T R : K)
    (trace : R*(Y-T)=A-Y*T) :
    (R^2-A)*(Y-T)^2 = (Y^2-A)*(T^2-A) := by
  linear_combination (R*(Y-T)+(A-Y*T))*trace

theorem twist_transport {K : Type*} [Field K] (a b s k α x y : K)
    (an : α ≠ 0) (root : α^3=s) (model : b*k^6=a*s^2)
    (curve : y^2=x^3+b) :
    ((k/α)^3*y)^2=(((k/α)^2*x)^3)+a := by
  have coeff : (k/α)^6*b=a := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 6 an)]
    rw [show α^6=(α^3)^2 by ring, root, mul_comm, model]
  linear_combination (k/α)^6*curve + coeff

theorem transport_difference (S s r u k : ℚ) (us : u ≠ 0) (ks : k ≠ 0)
    (rs : r ≠ 0) (ss : s ≠ 0) (scale : S=s*r^3) :
    (k^3/s)*(8*S^2/(u*r*k)^3)=8*S/u^3 := by
  rw [scale]
  field_simp [us,ks,rs,ss]

theorem cayley_factors {K : Type*} [CommRing K] (c Y T R : K)
    (trace : R*(Y-T)=c^2-Y*T) :
    (R+c)*(Y-T)= -(Y+c)*(T-c) ∧ (R-c)*(Y-T)= -(Y-c)*(T+c) := by
  constructor <;> linear_combination trace

def eone {K : Type*} [CommRing K] (a b c : K) := a+b+c
def etwo {K : Type*} [CommRing K] (a b c : K) := a*b+a*c+b*c

theorem common_gauge {K : Type*} [CommRing K] (t a b c d e f : K)
    (product : a*b*c=d*e*f)
    (translated : (t*a-1)*(t*b-1)*(t*c-1)=(t*d-1)*(t*e-1)*(t*f-1)) :
    t*(eone a b c-eone d e f-t*(etwo a b c-etwo d e f))=0 := by
  unfold eone etwo
  linear_combination translated-t^3*product

theorem coefficients_distinguish {K : Type*} [Field K] (a b c d e f : K)
    (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f)
    (product : a*b*c=d*e*f)
    (linear : eone a b c=eone d e f) (quadratic : etwo a b c=etwo d e f) :
    False := by
  unfold eone at linear
  unfold etwo at quadratic
  have zero : (a-d)*(a-e)*(a-f)=0 := by
    linear_combination a^2*linear-a*quadratic+product
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ad) (sub_ne_zero.mpr ae))
    (sub_ne_zero.mpr af)) zero

theorem gauge_recovers {K : Type*} [Field K] (t a b c d e f : K)
    (tn : t ≠ 0) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f)
    (product : a*b*c=d*e*f)
    (translated : (t*a-1)*(t*b-1)*(t*c-1)=(t*d-1)*(t*e-1)*(t*f-1)) :
    etwo a b c-etwo d e f ≠ 0 ∧
      t=(eone a b c-eone d e f)/(etwo a b c-etwo d e f) := by
  have h := (mul_eq_zero.mp (common_gauge t a b c d e f product translated)).resolve_left tn
  have nz : etwo a b c-etwo d e f ≠ 0 := by
    intro zero
    have same := sub_eq_zero.mp (show eone a b c-eone d e f=0 by simpa [zero] using h)
    exact coefficients_distinguish a b c d e f ad ae af product same (sub_eq_zero.mp zero)
  exact ⟨nz,(eq_div_iff nz).mpr (sub_eq_zero.mp h).symm⟩

theorem gauge_arm_products {K : Type*} [CommRing K] (a b c d e f : K)
    (product : a*b*c=d*e*f) :
    let L := eone a b c-eone d e f
    let Q := etwo a b c-etwo d e f
    (a-d)*(a-e)*(a-f)=a*(L*a-Q) ∧ (a-d)*(b-d)*(c-d)=d*(L*d-Q) := by
  dsimp [eone,etwo]
  constructor <;> linear_combination product

/-- Clearing the nine crossing factors gives a homogeneous degree-six
projective root reading, with no twist coefficient. -/
theorem degree_six_reading {K : Type*} [Field K] (a b c d e f : K)
    (product : a*b*c=d*e*f)
    (h₁ : (eone a b c-eone d e f)*a-(etwo a b c-etwo d e f) ≠ 0)
    (h₂ : (eone a b c-eone d e f)*d-(etwo a b c-etwo d e f) ≠ 0) :
    let L := eone a b c-eone d e f
    let Q := etwo a b c-etwo d e f
    ((d-a)/((L*a-Q)*(L*d-Q))) *
      ((a-d)*(a-e)*(a-f)*(b-d)*(b-e)*(b-f)*(c-d)*(c-e)*(c-f)) =
      -a*d*(b-e)*(b-f)*(c-e)*(c-f) := by
  dsimp only
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero h₁ h₂)).mpr
  obtain ⟨left,right⟩ := gauge_arm_products a b c d e f product
  calc
    _ = -((a-d)*(a-e)*(a-f))*((a-d)*(b-d)*(c-d))*
        ((b-e)*(b-f)*(c-e)*(c-f)) := by ring
    _ = _ := by rw [left,right]; ring

#print axioms signed_ordinate_bridge
#print axioms cross_abscissa_product
#print axioms cross_ordinate_square
#print axioms twist_transport
#print axioms transport_difference
#print axioms cayley_factors
#print axioms common_gauge
#print axioms coefficients_distinguish
#print axioms gauge_recovers
#print axioms gauge_arm_products
#print axioms degree_six_reading

end OMA.SemiMagicCubes.WholeSquareHeronPencilCoupling
