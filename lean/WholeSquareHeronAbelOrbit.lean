import WholeSquareHeronFixedTwist
import WholeSquareCanonicalPrimitive

/-! Reconstruction and elementary arithmetic on the common Heron sextic orbit. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronAbelOrbit

open WholeSquareUnitaryCubes (I first second third)

/-- Read the first of the three complementary root products from one
ordered packet, with the original trace sign. -/
def readProduct {F : Type*} [Field F] (xab xac xbc yab yac : F) :=
  (yab+yac)*xbc/(2*xab*xac)

theorem read_packet {F : Type*} [Field F] [CharZero F] (a b c : F)
    (an : a≠0) (bn : b≠0) (cn : c≠0) :
    readProduct (4*a*b) (4*a*c) (4*b*c) (4*(a^3+b^3-c^3)) (4*(a^3+c^3-b^3))=a := by
  unfold readProduct
  field_simp
  ring

theorem read_weight {F : Type*} [Field F] [CharZero F] (d xab xac xbc yab yac : F)
    (dn : d≠0) (bn : xab≠0) (cn : xac≠0) :
    readProduct (xab/d^2) (xac/d^2) (xbc/d^2) (yab/d^3) (yac/d^3)
      =readProduct xab xac xbc yab yac/d := by
  unfold readProduct
  field_simp

theorem line_ratio {F : Type*} [Field F] (x y z d : F) (yn : y≠0) (zn : z≠0) (dn : d≠0) :
    (x*z/d)/(y*z/d)=x/y := by
  field_simp

theorem recover_dilation {F : Type*} [Field F] (x y d : F) (xn : x≠0) (yn : y≠0) (dn : d≠0) :
    x*y/(x*y/d)=d := by
  field_simp

/-- Two nonzero raw coordinates of weights two and three recover the
common normalization field, even when they are taken from different marks. -/
theorem recover_field_parameter {F : Type*} [Field F] (X Y d : F)
    (Xn : X≠0) (Yn : Y≠0) (dn : d≠0) :
    (Y/(Y/d^3))/(X/(X/d^2))=d := by
  field_simp

theorem trace_nonzero_some {F : Type*} [Field F] [CharZero F] (a b c : F) (an : a≠0) :
    a+b-c≠0 ∨ a+c-b≠0 ∨ b+c-a≠0 := by
  by_contra! h
  apply an
  linear_combination (h.1+h.2.1)/2

/-- If the sum of twist conjugates is rational, then its CM coefficient
vanishes whenever the twist generator lies outside the CM field. -/
theorem trace_coefficient_zero {F : Type*} [Field F] (K : Subfield F) {d a : F}
    (outside : d∉K) (coefficient : a∈K) (trace_mem : a*d∈K) : a=0 := by
  by_contra hn
  have inside := K.mul_mem (K.inv_mem coefficient) trace_mem
  rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul] at inside
  exact outside inside

theorem full_orbit_sum {A : Type*} [AddCommGroup A] (P Q R : A) :
    P+Q+R+(-P)+(-Q)+(-R)=0 := by abel

/-- The subfield exceptions for the minimal orbit trace in the Eisenstein
field reduce to the two rational sixth-power classes 1 and -27. -/
theorem exceptional_real_coefficient (a b : ℚ)
    (imaginary_zero : a*b*(a^2-b^2)*(a^2-9*b^2)=0) :
    let realPart := a^6-45*a^4*b^2+135*a^2*b^4-27*b^6
    (∃ q : ℚ, realPart=q^6) ∨ ∃ q : ℚ, realPart=(-27)*q^6 := by
  dsimp only
  rcases mul_eq_zero.mp imaginary_zero with first | three
  · rcases mul_eq_zero.mp first with ab | one
    · rcases mul_eq_zero.mp ab with az | bz
      · right
        exact ⟨b,by rw [az]; ring⟩
      · left
        exact ⟨a,by rw [bz]; ring⟩
    · have factor : (a-b)*(a+b)=0 := by linear_combination one
      rcases mul_eq_zero.mp factor with eq | eq
      · left
        refine ⟨2*b,?_⟩
        rw [sub_eq_zero.mp eq]
        ring
      · left
        have en : a= -b := by linarith only [eq]
        refine ⟨2*b,?_⟩
        rw [en]
        ring
  · have factor : (a-3*b)*(a+3*b)=0 := by linear_combination three
    rcases mul_eq_zero.mp factor with eq | eq
    · right
      refine ⟨2*b,?_⟩
      rw [sub_eq_zero.mp eq]
      ring
    · right
      have en : a= -(3*b) := by linarith only [eq]
      refine ⟨2*b,?_⟩
      rw [en]
      ring

/-- The four-corner product, indexed by omitted row and column. -/
def corners {F : Type*} [CommMonoid F] (g : I → I → F) (r c : I) :=
  let i := first (third r)
  let j := second (third r)
  let k := first (third c)
  let l := second (third c)
  g i k*g i l*g j k*g j l

def heightMonomial {F : Type*} [CommMonoid F] (p : I → I → F) (r c : I) :=
  (p r c*corners p r c)^2

/-- Clearing a common monomial denominator turns the fourth-power root
coordinates into homogeneous monomials of degree ten in the marks. -/
theorem projective_inverse_monomial {F : Type*} [CommRing F] (g : I → I → F) (r c : I) :
    heightMonomial (corners g) r c=(g r c)^4*∏ i, ∏ j, corners g i j := by
  fin_cases r <;> fin_cases c <;>
    simp [heightMonomial,corners,first,second,third,Fin.prod_univ_three] <;> ring

theorem height_monomial_dilate {F : Type*} [CommRing F] (s : F) (p : I → I → F) (r c : I) :
    heightMonomial (fun i j => s*p i j) r c=s^10*heightMonomial p r c := by
  unfold heightMonomial corners
  ring

/-- For primitive positive integral roots, bounding the primitive integral
projective abscissae by B gives the exact power bound on every root. -/
theorem primitive_abscissa_height (g p : I → I → ℤ) {s B : ℤ}
    (primitive : PrimitiveRoots.Primitive g) (positive : ∀ i j, 0<g i j)
    (sp : 0<s) (normalize : ∀ i j, corners g i j=s*p i j)
    (bound : ∀ i j, 0<p i j ∧ p i j≤B) (r c : I) :
    (g r c)^4≤B^10 := by
  let T := ∏ i, ∏ j, corners g i j
  have cpos (i j : I) : 0<corners g i j := by
    rw [normalize]
    exact mul_pos sp (bound i j).1
  have Tp : 0<T := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => cpos i j
  have as_fn : corners g=fun i j => s*p i j := by funext i j; exact normalize i j
  have balance (i j : I) : s^10*heightMonomial p i j=(g i j)^4*T := by
    have e := projective_inverse_monomial g i j
    change heightMonomial (corners g) i j=(g i j)^4*T at e
    rw [←height_monomial_dilate,←as_fn]
    exact e
  have prim₄ : PrimitiveRoots.Primitive (fun i j => (g i j)^4) := by
    intro q qp div
    exact primitive q qp fun i j => (Nat.prime_iff_prime_int.mp qp).dvd_of_dvd_pow (div i j)
  have every (i j : I) : s^10∣T*(g i j)^4 := ⟨heightMonomial p i j,by rw [mul_comm T,←balance]⟩
  obtain ⟨m,hm⟩ := WholeSquareCanonicalPrimitive.primitive_cancel prim₄
    (fun i j => pow_pos (positive i j) _) (pow_pos sp _) every
  have mpos : 0 < m := pos_of_mul_pos_right (hm ▸ Tp) (pow_nonneg sp.le _)
  have value : heightMonomial p r c=(g r c)^4*m := by
    apply mul_left_cancel₀ (pow_ne_zero 10 sp.ne')
    rw [balance,hm]
    ring
  have Bp : 0<B := (bound 0 0).1.trans_le (bound 0 0).2
  have middle (i j : I) : corners p i j≤B*B*B*B := by
    dsimp only [corners]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul (bound _ _).2 (bound _ _).2 (bound _ _).1.le Bp.le)
        (bound _ _).2 (bound _ _).1.le (mul_nonneg Bp.le Bp.le))
      (bound _ _).2 (bound _ _).1.le (mul_nonneg (mul_nonneg Bp.le Bp.le) Bp.le)
  have m_one : (1:ℤ) ≤ m := by omega
  calc
    _ ≤ (g r c)^4*m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left m_one (by positivity : 0≤(g r c)^4)
    _ = heightMonomial p r c := value.symm
    _ ≤ (B*(B*B*B*B))^2 := by
      unfold heightMonomial
      have pp : 0≤p r c := (bound r c).1.le
      have pc : 0≤corners p r c := by
        unfold corners
        exact mul_nonneg (mul_nonneg (mul_nonneg (bound _ _).1.le (bound _ _).1.le)
          (bound _ _).1.le) (bound _ _).1.le
      exact pow_le_pow_left₀ (mul_nonneg pp pc)
        (mul_le_mul (bound r c).2 (middle r c) pc Bp.le) _
    _ = _ := by ring

#print axioms read_packet
#print axioms read_weight
#print axioms line_ratio
#print axioms recover_dilation
#print axioms recover_field_parameter
#print axioms trace_nonzero_some
#print axioms trace_coefficient_zero
#print axioms full_orbit_sum
#print axioms exceptional_real_coefficient
#print axioms projective_inverse_monomial
#print axioms height_monomial_dilate
#print axioms primitive_abscissa_height

end OMA.SemiMagicCubes.WholeSquareHeronAbelOrbit
