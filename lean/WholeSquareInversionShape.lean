import WholeSquareProjectiveSupportFiniteness

/-! Exact four-product constraints and four elliptic quotients of the
fixed inversion rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareInversionShape

open scoped BigOperators

def inversionGrid {K : Type*} [Field K] (r u v x y w z e : K) :
    Fin 3 → Fin 3 → K :=
  ![![1,u,w], ![v,r*u*v,z], ![x,y,e]]

def relativeProduct {K : Type*} [Field K] (g : Fin 3 → Fin 3 → K)
    (σ : Equiv.Perm (Fin 3)) : K :=
  (∏ i, g i (σ i))/(g 0 1*g 1 0*g 2 2)

/-- The four transversals that avoid the complementary cell, with the
actual crossed transversal as denominator. -/
theorem four_products {K : Type*} [Field K] (r u v x y w z e : K)
    (hu : u≠0) (hv : v≠0) (he : e≠0) :
    let G := inversionGrid r u v x y w z e
    relativeProduct G 1=r ∧
    relativeProduct G (Equiv.swap 0 2)=r*x*w/e ∧
    relativeProduct G (Equiv.swap 0 1*Equiv.swap 0 2)=y*w/(u*e) ∧
    relativeProduct G (Equiv.swap 0 2*Equiv.swap 0 1)=x*z/(v*e) ∧
    relativeProduct G (Equiv.swap 1 2)=y*z/(u*v*e) := by
  dsimp only
  simp only [relativeProduct, Fin.prod_univ_three]
  refine ⟨?_,?_,?_,?_,?_⟩
  · change 1*(r*u*v)*e/(u*v*e)=r
    field_simp [hu,hv,he]
  · change w*(r*u*v)*x/(u*v*e)=r*x*w/e
    field_simp [hu,hv,he]
  · change w*v*y/(u*v*e)=y*w/(u*e)
    field_simp [hu,hv,he]
  · change u*z*x/(u*v*e)=x*z/(v*e)
    field_simp [hu,hv,he]
  · change 1*z*y/(u*v*e)=y*z/(u*v*e)
    rw [one_mul,mul_comm z y]

theorem repeated_corner_products {K : Type*} [Field K] (r u v : K)
    (hu : u≠0) (hv : v≠0) :
    let G := inversionGrid r u v 1 u 1 v 1
    relativeProduct G (Equiv.swap 0 2)=r ∧
    relativeProduct G (Equiv.swap 0 1*Equiv.swap 0 2)=1 ∧
    relativeProduct G (Equiv.swap 0 2*Equiv.swap 0 1)=1 ∧
    relativeProduct G (Equiv.swap 1 2)=1 := by
  simpa [hu,hv,mul_ne_zero hu hv] using (four_products r u v 1 u 1 v 1 hu hv one_ne_zero).2

/-- Numerator identity behind the cubic sums of the two parity classes. -/
theorem cubic_numerators {K : Type*} [Field K] (R U V P Q : K)
    (h : R*U*V=U+V-1) :
    R*U*V*P*Q+(P+U-1)*(Q+V-1)+U*V*(P+Q-1) =
      V*(P+U-1)*Q+U*P*(Q+V-1)+R*U*V*(P+Q-1) := by
  linear_combination ((P-1)*(Q-1))*h

theorem product_relation {K : Type*} [Field K] (r u v x y w z e : K)
    (hu : u≠0) (hv : v≠0) (he : e≠0) :
    (r*x*w/e)*(y*z/(u*v*e))=r*(y*w/(u*e))*(x*z/(v*e)) := by
  field_simp [hu,hv,he]

/-- The two genus-two coordinates are the product and ratio of the corner
roots. Their discriminants are reciprocal sextics. -/
theorem reciprocal_sextics {K : Type*} [Field K] (r u v : K)
    (hr : r≠0) (hv : v≠0) (h : 1+(r*u*v)^3=u^3+v^3) :
    let w := r*u*v
    let j := u/v
    (2*u^3-1-w^3)^2=w^6+(2-4/r^3)*w^3+1 ∧
      (2*r^3*u^3-1-j^3)^2=j^6+(2-4*r^3)*j^3+1 := by
  dsimp only
  constructor
  · have eq : (4/r^3)*(r*u*v)^3=4*u^3*v^3 := by field_simp [hr]
    rw [sub_mul,eq]
    linear_combination -4*u^3*h
  · have eq : (u/v)^3*v^3=u^3 := by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hv)]
    have q : r^3*u^3*u^3-u^3-u^3*(u/v)^3+(u/v)^3=0 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hv)
      rw [zero_mul]
      calc
        _ = r^3*u^3*u^3*v^3-u^3*v^3-u^3*((u/v)^3*v^3)+(u/v)^3*v^3 := by ring
        _ = _ := by rw [eq]; linear_combination u^3*h
    linear_combination 4*r^3*q

/-- Both reciprocal involutions of an even-degree model give these
explicit elliptic quartics on the nonzero-coordinate chart. -/
theorem elliptic_coordinates {K : Type*} [Field K] {w y c : K}
    (hw : w≠0) (eq : y^2=w^6+c*w^3+1) :
    let s := w+1/w
    (y*(w+1)/w^2)^2=(s+2)*(s^3-3*s+c) ∧
      (y*(w-1)/w^2)^2=(s-2)*(s^3-3*s+c) := by
  dsimp only
  constructor
  · field_simp [hw]
    linear_combination (w+1)^2*eq
  · field_simp [hw]
    linear_combination (w-1)^2*eq

theorem recover_mark {K : Type*} [Field K] {w : K} (hw : w≠0) :
    w^2-(w+1/w)*w+1=0 := by
  field_simp [hw]
  ring

theorem physical_product {r u v : ℚ} (rp : 0<r) (u1 : 1<u) (v1 : 1<v)
    (h : 1+(r*u*v)^3=u^3+v^3) : 1<r*u ∧ 1<r*v ∧ 1<r*u*v := by
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have f (a b : ℚ) (a1 : 1<a) (b1 : 1<b) (e : 1+(r*a*b)^3=a^3+b^3) :
      1<r*a := by
    have q : ((r*a)^3-1)*b^3=a^3-1 := by linear_combination e
    have P : 0 < ((r*a)^3-1)*b^3 := by
      rw [q]
      exact sub_pos.mpr (mono a1)
    have z := pos_of_mul_pos_left P (pow_pos (one_pos.trans b1) 3).le
    exact mono.lt_iff_lt.mp (by linarith only [z])
  have a := f u v u1 v1 h
  have b := f v u v1 u1 (by linear_combination h)
  exact ⟨a,b,a.trans (by simpa using mul_lt_mul_of_pos_left v1 (mul_pos rp (by linarith)))⟩

/-- The perpendicular gap ratio in the parameter notes differs from
the crossed-product ratio. Keeping both fixes a quadratic in the corner cube. -/
theorem gap_ratio_quadratic {K : Type*} [Field K] {R U V k : K}
    (corner : 1+R*U*V=U+V) (gap : k*(U-1)=V-1) :
    R*k*U^2-((R+1)*k+(1-R))*U+k=0 := by
  linear_combination corner+(R*U-1)*gap

/-- Two quotients of the actual four ratios mark the adjacent rectangles.
Their cube equations retain one corner of the original shape. -/
theorem adjacent_labels {K : Type*} [Field K] {u v x y w z e : K}
    (hu : u≠0) (hv : v≠0) (hx : x≠0) (hy : y≠0) (hw : w≠0) (hz : z≠0)
    (he : e≠0) (f : y^3=x^3+u^3-1) (g : z^3=w^3+v^3-1) :
    let b := y*w/(u*e)
    let c := x*z/(v*e)
    let d := y*z/(u*v*e)
    (d/c)*u=y/x ∧ (d/b)*v=z/w ∧
      (((d/c)*u)^3-1)*x^3=u^3-1 ∧ (((d/b)*v)^3-1)*w^3=v^3-1 := by
  dsimp only
  have first : (y*z/(u*v*e))/(x*z/(v*e))*u=y/x := by
    field_simp [hu,hv,hx,hz,he]
  have second : (y*z/(u*v*e))/(y*w/(u*e))*v=z/w := by
    field_simp [hu,hv,hy,hw,he]
  refine ⟨first,second,?_,?_⟩
  · rw [first,div_pow,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hx),one_mul,f]
    ring
  · rw [second,div_pow,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hw),one_mul,g]
    ring

/-- Once the two adjacent labels are set, the remaining cube-product
equation loses its dependence on the original corner coordinates. -/
theorem adjacent_product_budget {K : Type*} [Field K] {R U V P Q X Y : K}
    (hu : U≠0) (hv : V≠0) (corner : 1+R*U*V=U+V)
    (ax : (X*U-1)*P=U-1) (ay : (Y*V-1)*Q=V-1) :
    (1-R)*(P+Q-1)=((1-R)-(1-X)*(1-Y))*P*Q := by
  have u : (U-1)*(P-1)=(1-X)*U*P := by linear_combination ax
  have v : (V-1)*(Q-1)=(1-Y)*V*Q := by linear_combination ay
  have uv : (U-1)*(V-1)=(1-R)*U*V := by linear_combination corner
  have h : (U*V)*((1-R)*(P-1)*(Q-1))=(U*V)*((1-X)*(1-Y)*P*Q) := by
    calc
      _ = ((U-1)*(P-1))*((V-1)*(Q-1)) := by
        calc
          _ = ((1-R)*U*V)*((P-1)*(Q-1)) := by ring
          _ = _ := by rw [←uv]; ring
      _ = _ := by rw [u,v]; ring
  have c := mul_left_cancel₀ (mul_ne_zero hu hv) h
  linear_combination -c

#print axioms four_products
#print axioms repeated_corner_products
#print axioms cubic_numerators
#print axioms product_relation
#print axioms reciprocal_sextics
#print axioms elliptic_coordinates
#print axioms recover_mark
#print axioms physical_product
#print axioms gap_ratio_quadratic
#print axioms adjacent_labels
#print axioms adjacent_product_budget

end OMA.SemiMagicCubes.WholeSquareInversionShape
