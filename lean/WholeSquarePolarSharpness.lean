import WholeSquarePolarHeight
import WholeSquareOuterSlopeDenominators

/-! Algebra, divisibility and coefficient checks for the polar sharpness test. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarSharpness
open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale WholeSquarePolarHeight
open WholeSquareReverseRowConjugate

def inverseFirst {R : Type*} [CommRing R] (c d v : R) := (-2*c+d)^2-(c-v)*c
def inverseMiddle {R : Type*} [CommRing R] (c d v : R) := (c-v)^2-c*(-2*c+d)
def inverseLast {R : Type*} [CommRing R] (c d v : R) := c^2-(-2*c+d)*(c-v)

theorem inverse_steps {R : Type*} [CommRing R] (c d v : R) :
    inverseMiddle c d v-inverseFirst c d v=(d-v)*(3*c-d-v) ∧
    inverseLast c d v-inverseMiddle c d v=v*(d-v) ∧
    inverseLast c d v-inverseFirst c d v=(d-v)*(3*c-d) ∧
    3*c^2-inverseLast c d v=c*d+(2*c-d)*v := by
  constructor
  · unfold inverseMiddle inverseFirst
    ring
  constructor
  · unfold inverseLast inverseMiddle
    ring
  constructor
  · unfold inverseLast inverseFirst
    ring
  · unfold inverseLast
    ring

private theorem scale_content (s a b c : ℤ) :
    content (s*a) (s*b) (s*c)=(s.natAbs:ℤ)*content a b c := by
  simp [content,Int.natAbs_mul,Nat.gcd_mul_left]

private theorem content_dvd (a b c : ℤ) :
    content a b c ∣ a ∧ content a b c ∣ b ∧ content a b c ∣ c := by
  simp only [content,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact ⟨Nat.gcd_dvd_left ..,(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..),
    (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)⟩

private theorem consecutive_gcd {a b : ℤ} (e : b=a+1) : Int.gcd a b=1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨-1,1,?_⟩
  rw [e]
  ring

/-- The example attains the leading constant 3 as its parameter grows. -/
theorem sharp_line {c : ℤ} (hc : 2 ≤ c) :
    let x := inverseFirst c 2 1
    let y := inverseMiddle c 2 1
    let z := inverseLast c 2 1
    0<x ∧ x<y ∧ y<z ∧ content x y z=1 ∧ polarLast x y z=c ∧
      z=3*c^2-4*c+2 := by
  let a := -2*c+2
  let b := c-1
  let x := inverseFirst c 2 1
  let y := inverseMiddle c 2 1
  let z := inverseLast c 2 1
  let J := conjugateNorm a b c
  have x0 : 0<x := by
    have e : x=(c-1)*(3*c-4) := by dsimp [x,inverseFirst]; ring
    rw [e]
    exact mul_pos (by omega) (by omega)
  obtain ⟨e,f,_,_⟩ := inverse_steps c (2:ℤ) 1
  have xy : x<y := by dsimp [x,y]; omega
  have yz : z=y+1 := by dsimp [y,z]; omega
  have one : content x y z=1 := by
    unfold content
    change (Nat.gcd x.natAbs (Int.gcd y z):ℤ)=1
    rw [consecutive_gcd yz,Nat.gcd_one_right]
    rfl
  have pol : content a b c=1 := by
    unfold content
    change (Nat.gcd a.natAbs (Int.gcd b c):ℤ)=1
    rw [consecutive_gcd (show c=b+1 by dsimp [b]; omega),Nat.gcd_one_right]
    rfl
  have p0 : 0<J := by
    have law : J=9*(c-2)^2+21*(c-2)+13 := by dsimp [J,conjugateNorm,a,b]; ring
    rw [law]
    nlinarith only [sq_nonneg (c-2),hc]
  have px : polar x y z=J*a := by
    dsimp [x,y,z,inverseFirst,inverseMiddle,inverseLast,a,b,J,conjugateNorm,polar]
    ring
  have py : polar y z x=J*b := by
    dsimp [x,y,z,inverseFirst,inverseMiddle,inverseLast,a,b,J,conjugateNorm,polar]
    ring
  have pz : polar z x y=J*c := by
    dsimp [x,y,z,inverseFirst,inverseMiddle,inverseLast,a,b,J,conjugateNorm,polar]
    ring
  have k : polarContent x y z=J := by
    rw [polarContent,px,py,pz,scale_content,pol,mul_one,Int.natAbs_of_nonneg p0.le]
  have last : polarLast x y z=c := by
    rw [polarLast,pz,k,Int.mul_ediv_cancel_left _ p0.ne']
  exact ⟨x0,xy,by omega,one,last,by dsimp [z,inverseLast]; ring⟩

/-- Near the sharp constant the inverse primitive line has no remaining common scale. -/
theorem near_inverse {x y z : ℤ} (x0 : 0<x) (xy : x<y) (yz : y<z)
    (prim : content x y z=1) (near : 3*(polarLast x y z)^2<2*z) :
    let k := polarContent x y z
    let c := polarLast x y z
    let d := 2*c+polar x y z/k
    let v := c-polar y z x/k
    x=inverseFirst c d v ∧ y=inverseMiddle c d v ∧ z=inverseLast c d v := by
  let k := polarContent x y z
  let a := polar x y z/k
  let b := polar y z x/k
  let c := polarLast x y z
  have h := inverse_height x0 xy yz
  simp only [prim,Int.ediv_one] at h
  change 0<c ∧ z∣c^2-a*b ∧ z ≤ c^2-a*b ∧ c^2-a*b<3*c^2 ∧ _ at h
  obtain ⟨w,hw⟩ := h.2.1
  have zp := x0.trans (xy.trans yz)
  have w1 : w=1 := by
    have w0 : 0<w := pos_of_mul_pos_right (hw ▸ (zp.trans_le h.2.2.1)) zp.le
    by_contra e
    have w2 : 2 ≤ w := by omega
    have bot := mul_le_mul_of_nonneg_left w2 zp.le
    nlinarith only [bot,h.2.2.2.1,near,hw]
  have zf : c^2-a*b=z := by simpa [w1] using hw
  obtain ⟨da,db,dc⟩ := content_dvd (polar x y z) (polar y z x) (polar z x y)
  have ka : k*a=polar x y z := Int.mul_ediv_cancel' da
  have kb : k*b=polar y z x := Int.mul_ediv_cancel' db
  have kc : k*c=polar z x y := Int.mul_ediv_cancel' dc
  have kz : k≠0 := by
    intro e
    have p : 0<polar z x y := by
      unfold polar
      nlinarith only [mul_lt_mul_of_pos_left xy (x0.trans (xy.trans yz)),
        mul_lt_mul_of_pos_right (xy.trans yz) (x0.trans xy),
        mul_lt_mul_of_pos_left yz (x0.trans (xy.trans yz))]
    rw [e,zero_mul] at kc
    exact p.ne' kc.symm
  have inv (u v w X Y Z : ℤ) (e0 : k*u=polar X Y Z)
      (e1 : k*v=polar Y Z X) (e2 : k*w=polar Z X Y) :
      k^2*(u^2-v*w)=X*conjugateNorm X Y Z := by
    rw [show k^2*(u^2-v*w)=(k*u)^2-(k*v)*(k*w) by ring,e0,e1,e2]
    exact polar_involution X Y Z
  have e0 := inv a b c x y z ka kb kc
  have e1 := inv b c a y z x kb kc ka
  have e2 := inv c a b z x y kc ka kb
  rw [zf] at e2
  have scale : k^2=conjugateNorm x y z := by
    apply mul_right_cancel₀ zp.ne'
    unfold conjugateNorm at e2 ⊢
    linear_combination e2
  have fx : a^2-b*c=x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 kz)
    rw [e0]
    linear_combination -x*scale
  have fy : b^2-c*a=y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 kz)
    rw [e1]
    unfold conjugateNorm at *
    linear_combination -y*scale
  change x=inverseFirst c (2*c+a) (c-b) ∧
    y=inverseMiddle c (2*c+a) (c-b) ∧ z=inverseLast c (2*c+a) (c-b)
  unfold inverseFirst inverseMiddle inverseLast
  refine ⟨?_,?_,?_⟩
  · linear_combination -fx
  · linear_combination -fy
  · linear_combination -zf

/-- A determinant term meets the chosen row and column either in two positions
or at their intersection, which carries the whole product. -/
theorem cross_det_dvd {g : Grid ℤ} {s t : ℤ} {i j : Fin 3}
    (hr : ∀ b, s∣g i b) (hc : ∀ a, t∣g a j)
    (hit : s*t∣g i j) : s*t∣(Matrix.of g).det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  simp only [Matrix.of_apply]
  by_cases e : σ j=i
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),e]
    exact hit.mul_right _
  · let k := σ.symm i
    have nk : k≠j := by
      intro h
      apply e
      rw [← h]
      exact σ.apply_symm_apply i
    have mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨nk,Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _ mem,
      show σ k=i from σ.apply_symm_apply i, ← mul_assoc, mul_comm (g (σ j) j)]
    exact (mul_dvd_mul (hr k) (hc (σ j))).mul_right _

theorem primitive_cross_det_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) : (rowScale g i:ℤ)*(colScale g j:ℤ) ∣ (Matrix.of g).det := by
  apply cross_det_dvd (i := i) (j := j)
  · intro b
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    change rowScale g i ∣ WholeSquareArrangementCross.row g i b
    unfold rowScale WholeSquareArrangementCross.lineContent
    fin_cases b
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  · intro a
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    change colScale g j ∣ WholeSquareArrangementCross.col g j a
    unfold colScale WholeSquareArrangementCross.lineContent
    fin_cases a
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  · rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      cell_factors hg prim i j]
    exact dvd_mul_right _ _

/-- The three determinants of the Taylor coefficient matrices needed for
the constant and first-order terms of the divided-difference determinant. -/
theorem jet_determinants :
    (!![1,1,0;1,-2,3;0,3,-12] : Matrix (Fin 3) (Fin 3) ℚ).det=27 ∧
    (!![1,1,0;1,-2,-4;0,3,31] : Matrix (Fin 3) (Fin 3) ℚ).det=-81 ∧
    (!![1,1,0;1,-2,3;0,-4,31] : Matrix (Fin 3) (Fin 3) ℚ).det=-81 := by
  norm_num [Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

/-- Homogeneous terms of the cube equation determine the Taylor jet. -/
theorem cube_jet {R : Type*} [CommRing R] (h v : R) :
    let a := h+v
    let b := -2*h*v
    let c := 3*h*v*(h+v)
    let d := -4*h*v*(h^2+v^2)-12*h^2*v^2
    let e := 5*h*v*(h^3+v^3)+31*h^2*v^2*(h+v)
    3*b+3*a^2=3*(h^2+v^2) ∧
    3*c+6*a*b+a^3=h^3+v^3 ∧
    3*d+6*a*c+3*b^2+3*a^2*b=0 ∧
    3*e+6*a*d+6*b*c+3*a^2*c+3*a*b^2=0 := by
  dsimp only
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The linear corrections in the two integral measurements combine with
positive coefficients on both axes at every choice of intersection. -/
theorem combined_linear (x y I J : ℚ) :
    243*(1+(8/3)*((1-3*I)*x+(1-3*J)*y))-
      648*(1-3*(I*x+J*y))+405=648*(x+y) := by ring

/-- The arithmetic cutoff from the written uniform Taylor remainder.
Here y is the sum of the two ratios of the first inverse-step parameters. -/
theorem cutoff_from_residual (E : ℤ) {m d L y eta K : ℝ}
    (m0 : 0 < m) (d1 : 1 ≤ d) (L0 : 0 < L) (hL : L ≤ d^8)
    (hy : 1/m ≤ y) (ye : y ≤ eta) (ee : eta ≤ 2*d/m) (K0 : 0 ≤ K)
    (rem : |(E:ℝ)/L-648*y| ≤ K*eta^2) :
    m ≤ (1298+4*K)*d^9 := by
  by_contra! fail
  have d2 : d^2 ≤ d^9 := pow_le_pow_right₀ d1 (by decide)
  have d0 := zero_lt_one.trans_le d1
  have d9 : 0 < d^9 := pow_pos d0 _
  have small : 4*K*d^2 < m := calc
    _ ≤ 4*K*d^9 := mul_le_mul_of_nonneg_left d2 (by positivity)
    _ ≤ (1298+4*K)*d^9 := by nlinarith only [d9]
    _ < _ := fail
  have y0 : 0 < y := (one_div_pos.mpr m0).trans_le hy
  have eta0 := y0.trans_le ye
  have es : K*eta^2 ≤ 4*K*d^2/m^2 := by
    calc
      _ ≤ K*(2*d/m)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eta0.le ee 2) K0
      _ = _ := by ring
  have mcan : (1/m)*m^2=m := by field_simp [m0.ne'] <;> ring
  have rsmall : K*eta^2 < 1/m := es.trans_lt ((div_lt_iff₀ (pow_pos m0 2)).mpr (by simpa only [mcan] using small))
  have a := (abs_le.mp rem).1
  have b := (abs_le.mp rem).2
  have EL : 0 < (E:ℝ)/L := by linarith only [a,rsmall,hy,y0]
  have Epos : 0 < E := by exact_mod_cast ((div_pos_iff_of_pos_right L0).mp EL)
  have Eone : (1:ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  have up : (E:ℝ)/L ≤ 1298*d/m := by
    calc
      _ ≤ 649*y := by linarith only [b,rsmall,hy]
      _ ≤ 649*eta := mul_le_mul_of_nonneg_left ye (by norm_num)
      _ ≤ 649*(2*d/m) := mul_le_mul_of_nonneg_left ee (by norm_num)
      _ = _ := by ring
  have top : (E:ℝ) ≤ 1298*d^9/m := by
    calc
      _ ≤ (1298*d/m)*L := (div_le_iff₀ L0).mp up
      _ ≤ (1298*d/m)*d^8 := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  have big : 1298*d^9 < m := by nlinarith only [fail,mul_nonneg K0 d9.le]
  exact ((div_lt_one m0).mpr big).not_ge (Eone.trans top)

/-- On a rational line with fixed integral endpoints, the content of its
polar can cancel only a divisor of the fixed difference of endpoint cubes. -/
theorem fixed_endpoint_polar {a b p D : ℤ} (cop : IsCoprime p D) :
    polarContent (a*D) p (b*D) ∣ b^3-a^3 := by
  let k := polarContent (a*D) p (b*D)
  obtain ⟨ka,kb,kc⟩ := content_dvd (polar (a*D) p (b*D)) (polar p (b*D) (a*D))
    (polar (b*D) (a*D) p)
  obtain ⟨r,s,e⟩ := cop.pow_left (m:=2)
  have ncp : IsCoprime (polar p (b*D) (a*D)) D :=
    ⟨r,s+r*a*b*D,by unfold polar; linear_combination e⟩
  have cp : IsCoprime k D := ncp.of_isCoprime_of_dvd_left kb
  have kg : k∣(b^3-a^3)*D^2 := by
    rw [show (b^3-a^3)*D^2=b*polar (b*D) (a*D) p-a*polar (a*D) p (b*D) by
      unfold polar; ring]
    exact dvd_sub (kc.mul_left _) (ka.mul_left _)
  exact (cp.pow_right (n:=2)).dvd_of_dvd_mul_right kg

theorem fixed_endpoint_quadratic {a b p D : ℤ} (a0 : 0<a) (ad : a<b)
    (dp : 0<D) (pp : p<b*D) (cop : IsCoprime p D) :
    b*(b-a)*D^2 < (b^3-a^3)*polarLast (a*D) p (b*D) := by
  let k := polarContent (a*D) p (b*D)
  let V := polarLast (a*D) p (b*D)
  have b0 := a0.trans ad
  have pn : b*(b-a)*D^2 < polar (b*D) (a*D) p := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_left pp (mul_pos a0 dp)]
  have pn0 := (show 0<b*(b-a)*D^2 by positivity).trans pn
  have kp : 0<k := by
    dsimp [k,polarContent,content]
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr pn0.ne'))
  have kd : k*V=polar (b*D) (a*D) p :=
    Int.mul_ediv_cancel' (content_dvd _ _ _).2.2
  have vp := pos_of_mul_pos_right (kd ▸ pn0) kp.le
  have gap := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) ad)
  have up : k ≤ b^3-a^3 := Int.le_of_dvd gap (fixed_endpoint_polar (a:=a) (b:=b) cop)
  exact (kd ▸ pn).trans_le (mul_le_mul_of_nonneg_right up vp.le)

/-- Both vertical lines of the fixed-corner perimeter have quadratic polar
growth in their common middle-root denominator. -/
theorem perimeter_vertical {p q D : ℤ} (dp : 0<D) (pup : p<10*D) (qup : q<12*D)
    (cp : IsCoprime p D) (cq : IsCoprime q D) :
    4*D^2 < 111*polarLast D p (10*D) ∧
    4*D^2 < 111*polarLast (9*D) q (12*D) := by
  have a := fixed_endpoint_quadratic (a:=1) (b:=10) (by decide) (by decide) dp pup cp
  have b := fixed_endpoint_quadratic (a:=9) (b:=12) (by decide) (by decide) dp qup cq
  simp only [one_mul] at a
  constructor <;> nlinarith only [a,b,sq_nonneg D]

/-- The determinant detects a nonrational middle root on the fixed perimeter. -/
theorem perimeter_center_cofactor {R : Type*} [CommRing R] (u v x y m n : R) :
    (!![1,u,9;x,m,y;10,v,12] : Matrix (Fin 3) (Fin 3) R).det -
      (!![1,u,9;x,n,y;10,v,12] : Matrix (Fin 3) (Fin 3) R).det = -78*(m-n) := by
  simp [Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> ring

#print axioms inverse_steps
#print axioms sharp_line
#print axioms near_inverse
#print axioms primitive_cross_det_dvd
#print axioms jet_determinants
#print axioms cube_jet
#print axioms combined_linear
#print axioms cutoff_from_residual
#print axioms fixed_endpoint_polar
#print axioms fixed_endpoint_quadratic
#print axioms perimeter_vertical
#print axioms perimeter_center_cofactor

end OMA.SemiMagicCubes.WholeSquarePolarSharpness
