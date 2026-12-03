import WholeSquareRungeSixScore

/-! The shared cubic behind the four moving score pairs. Integrality of
any one moving Vandermonde difference recovers the missing rational root. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.SixScore

open Joint

private theorem represents (a b : ℤ) (bn : b≠0) (P : Point) (eq : b*P.x=a*P.y) :
    minor (fraction a b) P=0 := by
  have h := lift_minor (fraction_eq a b bn) eq
  exact (mul_eq_zero.mp (show b*minor (fraction a b) P=0 by simpa using h)).resolve_left bn

/-- Agreement with the original Runge score for the moving chart P and
fixed chart Q. Reversing their order merely changes both minor signs. -/
theorem score_eq_data (P Q : Data) :
    score P.x P.z P.d P.B ⟨Q.m,Q.n,Q.cop⟩ ⟨Q.e,Q.c,Q.frac⟩ P.y =
      P.B^9*Joint.residual P.d (slopeDet P Q)^3*Joint.residual P.d (valueDet P Q) := by
  let ps : Point := ⟨P.m,P.n,P.cop⟩
  let pv : Point := ⟨P.e,P.c,P.frac⟩
  have ws : (P.z-P.x)*ps.x=(P.y-P.x)*ps.y := by
    change (P.z-P.x)*P.m=(P.y-P.x)*P.n
    rw [P.w,P.u];ring
  have wv : P.d^3*pv.x=productAt P.x P.z P.y*pv.y := by
    change P.d^3*P.e=((P.y-P.x)*(P.z-P.x)*(P.z-P.y))*P.c
    linear_combination -P.v
  have h := represents _ _ (sub_ne_zero.mpr (P.xy.trans P.yz).ne') ps ws
  have j := represents _ _ (pow_ne_zero 3 P.dp.ne') pv wv
  unfold score
  rw [same_residual (fraction (P.y-P.x) (P.z-P.x)) ps ⟨Q.m,Q.n,Q.cop⟩ (h ▸ dvd_zero _),
    same_residual (fraction (productAt P.x P.z P.y) (P.d^3)) pv ⟨Q.e,Q.c,Q.frac⟩ (j ▸ dvd_zero _)]
  rfl

theorem residual_neg (d a : ℤ) : Joint.residual d (-a)=Joint.residual d a := by
  simp [Joint.residual]

/-- At fixed scale all three reduced product minors satisfy the same
primitive triangle identity as the three ordinary slopes. A change of
projective scale can cost at most that scale multiplier in a divisor. -/
theorem projective_rescale (P Q P' Q' : Point) {k a b : ℤ}
    (scaleP : a*P.x=k*P'.x) (scaleQ : a*Q.x=b*Q'.x)
    (denP : P.y=k*P'.y) (denQ : Q.y=b*Q'.y) :
    a*minor P Q=k*b*minor P' Q' := by
  unfold minor
  linear_combination Q.y*scaleP-P.y*scaleQ+k*P'.x*denQ-b*Q'.x*denP

/-- In a primitive full grid the products of the two exterior contents
on the two axes are coprime. Any actual perpendicular line divisors work. -/
theorem exterior_coprime {G : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid G)
    (pr : PrimitiveRoots.Primitive G) (r s : WholeSquareSingleLineHeight.Line G)
    {c e : ℤ} {j k : Fin 3} (hc : ∀ i,c∣G i j) (he : ∀ i,e∣G i k) :
    IsCoprime (r.d*s.d) (c*e) :=
  (((perpendicular_divides hg pr r hc).1.symm).mul_right (perpendicular_divides hg pr r he).1.symm).mul_left
    (((perpendicular_divides hg pr s hc).1.symm).mul_right (perpendicular_divides hg pr s he).1.symm)

/-- Both axes use the same coefficient t of their four raw Vandermonde
values. After removing the widths the quadratic terms cancel. -/
theorem transverse_products (x z y w t : ℤ) :
    (w-y)*productAt x z t-(z-x)*productAt y w t =
    (w-y)*(z-x)*((x+z-y-w)*t+y*w-x*z) := by unfold productAt;ring

/-- The normalized product coordinate, q = x*z + F/(z-x), equals
s*t-t^2 with s=x+z. Its cubic norm and rational inverse are explicit. -/
theorem product_resolvent {K : Type*} [CommRing K] {s t T q : K}
    (cube : t^3=T) (edge : q=s*t-t^2) :
    q^3+3*s*T*q+T^2-s^3*T=0 ∧ (s^2-q)*t=T+s*q ∧
      (s+t)*(s^2-q)=s^3+T := by
  rw [←cube,edge]
  constructor
  · ring
  exact ⟨by ring,by ring⟩

/-- A rational middle product on even one axis of an integral perimeter
forces the actual real central cube root to be rational. -/
theorem rational_product_iff {t : ℝ} {x z : ℤ} (ord : x<z) {T : ℤ} (cube : t^3=(T:ℝ))
    (tp : 0<t) :
    (∃ F : ℚ, (F:ℝ)=(t-x)*((z:ℝ)-x)*(z-t)) ↔ ∃ a : ℚ,(a:ℝ)=t := by
  have w : (z:ℝ)-(x:ℝ)≠0 := sub_ne_zero.mpr (by exact_mod_cast ord.ne')
  constructor
  · rintro ⟨F,hF⟩
    let s : ℚ := (x:ℚ)+z
    let q : ℚ := (x:ℚ)*z+F/((z:ℚ)-x)
    have edge : (q:ℝ)=(s:ℝ)*t-t^2 := by
      dsimp [q,s]
      push_cast
      rw [hF]
      field_simp [w]
      ring
    have e := (product_resolvent cube edge).2.1
    have nz : (s:ℝ)^2-(q:ℝ)≠0 := by
      rw [edge]
      nlinarith only [sq_nonneg ((s:ℝ)-t/2),sq_pos_of_pos tp]
    refine ⟨((T:ℚ)+s*q)/(s^2-q),?_⟩
    push_cast
    exact (div_eq_iff nz).mpr (by linarith only [e,mul_comm t ((s:ℝ)^2-(q:ℝ))])
  · rintro ⟨a,rfl⟩
    exact ⟨(a-x)*((z:ℚ)-x)*(z-a),by push_cast;rfl⟩

/-- A center-dependent rational raw Vandermonde difference is an exact
integral-center test, even when the other eight entries alone are cubes. -/
theorem rational_difference_iff_cube {x z T : ℤ} {t : ℝ} (ord : x<z)
    (cube : t^3=(T:ℝ)) (tp : 0<t) (E : ℚ) :
    (∃ v : ℚ,(v:ℝ)=(t-x)*((z:ℝ)-x)*(z-t)-(E:ℝ)) ↔ ∃ n : ℤ,n^3=T := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,ha⟩ := (rational_product_iff ord cube tp).mp
      ⟨v+E,by push_cast;linarith only [hv]⟩
    have h : a^3=(T:ℚ) := by exact_mod_cast (show (a:ℝ)^3=(T:ℝ) by rw [ha,cube])
    have e := congrArg Rat.den h
    simp only [Rat.den_pow,Rat.den_intCast] at e
    have d : a.den∣1 := by rw [← e];exact dvd_pow_self _ (by decide)
    have da := Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.mp d)
    rw [←da] at h
    exact ⟨a.num,by exact_mod_cast h⟩
  · rintro ⟨n,hn⟩
    have eq : t=(n:ℝ) := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
      (cube.trans (by exact_mod_cast hn.symm))
    exact ⟨((n:ℚ)-x)*((z:ℚ)-x)*(z-n)-E,by rw [eq];push_cast;rfl⟩

/-- A cubic congruence in the two-axis real center window forces actual
equality as soon as its modulus reaches the width in cube coordinates. -/
theorem cube_window_exact {M T t : ℤ} {lo hi : ℚ}
    (lc : lo < (t^3:ℤ)) (uc : ((t^3:ℤ):ℚ)<hi)
    (ltar : lo<(T:ℚ)) (utar : (T:ℚ)<hi) (width : hi-lo≤(M:ℚ))
    (cong : M∣t^3-T) : t^3=T := by
  apply WholeSquareCenterSlopeFilter.unique_candidate (M:=M) (r:=T) width lc uc ltar utar cong
  simp

/-- Bounding the two coordinates of each reduced point bounds its minor
without any common-gap assumption on the two triples. -/
theorem minor_box {P Q : Point} {X Y : ℤ} (px : 0≤P.x) (qx : 0≤Q.x)
    (py : 0≤P.y) (qy : 0≤Q.y) (p : P.x≤X) (q : Q.x≤X) (u : P.y≤Y) (v : Q.y≤Y) :
    |minor P Q|≤X*Y := by
  have a := mul_le_mul p v qy (px.trans p)
  have b := mul_le_mul q u py (qx.trans q)
  unfold minor
  exact abs_le.mpr ⟨by linarith only [b,mul_nonneg px qy],by linarith only [a,mul_nonneg qx py]⟩

/-- Even spending the entire absolute slope and product determinants
retains a floor when the raw gap is large and the line content small.
No central cube identity is required for this implication. -/
theorem raw_credit_floor {B d Z D V Δ : ℤ} (bp : 0<B) (dp : 0<d)
    (gap : Δ=B*d^3) (sl : |D|≤Z^2) (vl : |V|≤Z^3*d^3) :
    Δ^9*(|D|^3*|V|)≤Z^9*d^18*(B^9*d^12) := by
  have p := mul_le_mul (pow_le_pow_left₀ (abs_nonneg D) sl 3) vl (abs_nonneg V)
    (pow_nonneg (sq_nonneg Z) 3)
  rw [gap]
  nlinarith only [mul_le_mul_of_nonneg_left p (show 0≤(B*d^3)^9 by positivity)]

#print axioms cube_window_exact
#print axioms minor_box
#print axioms raw_credit_floor

#print axioms score_eq_data
#print axioms residual_neg
#print axioms projective_rescale
#print axioms exterior_coprime
#print axioms transverse_products
#print axioms product_resolvent
#print axioms rational_product_iff
#print axioms rational_difference_iff_cube
end OMA.SemiMagicCubes.WholeSquareRunge.SixScore

