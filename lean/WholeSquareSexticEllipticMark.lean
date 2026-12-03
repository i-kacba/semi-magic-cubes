import WholeSquareSexticLogRank
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! The translated elliptic image as an actual point of the Weierstrass group. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticEllipticMark

open WeierstrassCurve
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]

def curve (a d : K) : WeierstrassCurve K := ⟨3*a,0,-d,0,0⟩
abbrev E (a d : K) := (curve a d).toAffine

omit [CharZero K] in
theorem discriminant (a d : K) : (curve a d).Δ = -27*d^3*(a^3+d) := by
  simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,curve]
  ring

structure Chart (a d : K) where
  s : K
  t : K
  eqn : t^2+(a^3*s^3-1)*t-(a^3+d)*s^3=0
  regular : 1+a*s≠0

def U {a d : K} (P : Chart a d) := P.t+a^3*P.s^3
def X {a d : K} (P : Chart a d) := d*P.s/(1+a*P.s)^2
def Y {a d : K} (P : Chart a d) := d*U P/(1+a*P.s)^3

omit [CharZero K] in
theorem U_eq {a d : K} (P : Chart a d) :
    (U P)^2-d*P.s^3=(1+(a*P.s)^3)*U P := by
  unfold U
  linear_combination P.eqn

omit [CharZero K] in
/-- The two original Weierstrass coordinates have no division by two. -/
theorem image_eq {a d : K} (P : Chart a d) :
    Y P^2+3*a*X P*Y P-d*Y P=X P^3 := by
  unfold X Y
  field_simp [P.regular]
  linear_combination d^2 * U_eq P

theorem smooth {a d x y : K} (dn : d≠0) (kn : a^3+d≠0)
    (eq : y^2+3*a*x*y-d*y=x^3) : (E a d).Nonsingular x y := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero (show (curve a d).Δ≠0 by
    rw [discriminant]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ dn)) kn)).mp
  rw [Affine.equation_iff]
  dsimp [E,curve]
  linear_combination eq

noncomputable def image {a d : K} (dn : d≠0) (kn : a^3+d≠0) (P : Chart a d) :
    (E a d).Point := .some _ _ (smooth dn kn (image_eq P))

noncomputable def base {a d : K} (dn : d≠0) (kn : a^3+d≠0) : (E a d).Point :=
  .some 0 d (smooth dn kn (by ring))

noncomputable def mark {a d : K} (dn : d≠0) (kn : a^3+d≠0) (P : Chart a d) :
    (E a d).Point := image dn kn P-base dn kn

theorem at_origin {a d : K} (dn : d≠0) (kn : a^3+d≠0) :
    mark dn kn (⟨0,1,by ring,by simp⟩ : Chart a d)=0 := by
  simp [mark,image,base,X,Y,U]

noncomputable def formalZ {a d : K} : (E a d).Point → K
  | .zero => 0
  | .some x y _ => -x/y

/-- The cubic physical row determines the exact local chart, including its ordinate. -/
def ofRow {a d x y z : K} (xn : x≠0) (yn : y≠0) (zn : z≠0)
    (hy : y^3=x^3+a^3) (hz : z^3=x^3+(a^3+d))
    (reg : 1+a*(z/(x*y))≠0) : Chart a d where
  s := z/(x*y)
  t := x^3*(z/(x*y))^3
  regular := reg
  eqn := by
    let s := z/(x*y)
    have core : x^3*(x^3+a^3)*s^3=x^3+(a^3+d) := by
      dsimp [s]
      rw [←hy,←hz,div_pow,mul_pow]
      field_simp [xn,yn]
    change (x^3*s^3)^2+(a^3*s^3-1)*(x^3*s^3)-(a^3+d)*s^3=0
    linear_combination s^3*core

/-- Perform the subtraction of the marked infinity point in Mathlib's group law. -/
theorem translated_point {a d : K} (dn : d≠0) (kn : a^3+d≠0)
    (P : Chart a d) (sn : P.s≠0) :
    ∃ h : (E a d).Nonsingular (U P*(1+a*P.s)/P.s^2) (-U P*(1+a*P.s)^3/P.s^3),
      mark dn kn P=.some _ _ h := by
  classical
  have xn : X P≠0 := div_ne_zero (mul_ne_zero dn sn) (pow_ne_zero _ P.regular)
  let m := U P/(P.s*(1+a*P.s))
  have slope : Y P/X P=m := by
    dsimp [X,Y,m]
    field_simp [dn,sn,P.regular]
  have ix : m^2+3*a*m-X P=U P*(1+a*P.s)/P.s^2 := by
    calc
      _ = ((U P)^2-d*P.s^3+3*a*P.s*(1+a*P.s)*U P)/(P.s^2*(1+a*P.s)^2) := by
        dsimp [m,X]; simp only [div_pow,div_mul_eq_div_div]; field_simp [sn,P.regular]; ring
      _ = _ := by rw [U_eq]; field_simp [sn,P.regular]; ring
  have iy : -(m+3*a)*(U P*(1+a*P.s)/P.s^2)+d= -U P*(1+a*P.s)^3/P.s^3 := by
    have mx : m*(U P*(1+a*P.s)/P.s^2)=(U P)^2/P.s^3 := by
      have cancel (u s b : K) (hn : s≠0) (bn : b≠0) :
          u/(s*b)*(u*b/s^2)=u^2/s^3 := by field_simp
      exact cancel _ _ _ sn P.regular
    rw [neg_mul,add_mul,mx]
    field_simp [sn]
    linear_combination -(U_eq P)
  rw [mark,sub_eq_add_neg,add_comm (image dn kn P) _,image,base,Affine.Point.neg_some]
  rw [Affine.Point.add_of_X_ne (Ne.symm xn)]
  have sl : (E a d).slope 0 (X P) ((E a d).negY 0 d) (Y P)=m := by
    rw [Affine.slope_of_X_ne (Ne.symm xn)]
    simpa [Affine.negY,E,curve] using slope
  simp only [sl]
  have ax : (E a d).addX 0 (X P) m=U P*(1+a*P.s)/P.s^2 := by
    simp only [Affine.addX,E,curve,sub_zero]
    linear_combination ix
  have ay : (E a d).addY 0 (X P) ((E a d).negY 0 d) m= -U P*(1+a*P.s)^3/P.s^3 := by
    unfold Affine.addY Affine.negAddY
    rw [ax]
    simp [Affine.negY,E,curve]
    linear_combination iy
  generalize_proofs hp
  exact ⟨ax ▸ ay ▸ hp,by simp only [Affine.Point.some.injEq]; exact ⟨ax,ay⟩⟩

/-- The formal parameter depends only on s and the cubic embedding. -/
theorem parameter {a d : K} (dn : d≠0) (kn : a^3+d≠0) (P : Chart a d) (sn : P.s≠0) :
    formalZ (mark dn kn P)=P.s/(1+a*P.s)^2 := by
  obtain ⟨q,eq⟩ := translated_point dn kn P sn
  have un : U P≠0 := by
    intro z
    have e := U_eq P
    rw [z] at e
    simp at e
    exact e.elim dn sn
  rw [eq,formalZ]
  field_simp [sn,un,P.regular]

omit [CharZero K] in
/-- At the translated point the standard formal coordinates Z=-x/y, W=-1/y
give the denominator 1-a₁Z-2a₃W of the invariant differential. -/
theorem differential_denominator {a d : K} (P : Chart a d) (un : U P≠0) :
    (1-3*a*(P.s/(1+a*P.s)^2)+2*d*(P.s^3/(U P*(1+a*P.s)^3)))*
      (1+a*P.s)^3=2*P.t+a^3*P.s^3-1 := by
  field_simp [P.regular,un]
  unfold U
  linear_combination -2*P.eqn


noncomputable def formalW {a d : K} : (E a d).Point → K
  | .zero => 0
  | .some _ y _ => -1/y

theorem formal_w {a d : K} (dn : d≠0) (kn : a^3+d≠0) (P : Chart a d) (sn : P.s≠0) :
    formalW (mark dn kn P)=P.s^3/(U P*(1+a*P.s)^3) := by
  obtain ⟨q,eq⟩ := translated_point dn kn P sn
  rw [eq,formalW]
  simp [div_eq_mul_inv]

theorem base_three {a d : K} (dn : d≠0) (kn : a^3+d≠0) : (3:ℕ) • base dn kn=0 := by
  have negY : (E a d).negY 0 d=0 := by simp [Affine.negY,E,curve]
  have ne : d≠(E a d).negY 0 d := negY.symm ▸ dn
  have sl : (E a d).slope 0 0 d d= -3*a := by
    rw [Affine.slope_of_Y_ne rfl ne,negY]
    dsimp [E,curve]
    field_simp [dn]
    ring
  have ax : (E a d).addX 0 0 ((E a d).slope 0 0 d d)=0 := by
    rw [sl]; dsimp [Affine.addX,E,curve]; ring
  rw [base,three_nsmul,Affine.Point.add_self_of_Y_ne ne]
  rw [add_comm]
  apply Affine.Point.add_of_Y_eq ax
  rw [Affine.addY,ax,negY,Affine.negAddY,ax]
  dsimp [Affine.negY,E,curve]
  ring

def conjugate {a d : K} (P : Chart a d) : Chart a d where
  s := P.s
  t := 1-a^3*P.s^3-P.t
  regular := P.regular
  eqn := by linear_combination P.eqn

theorem conjugate_image {a d : K} (dn : d≠0) (kn : a^3+d≠0) (P : Chart a d) :
    image dn kn (conjugate P)= -image dn kn P := by
  rw [image,image,Affine.Point.neg_some,Affine.Point.some.injEq]
  refine ⟨rfl,?_⟩
  dsimp [Y,U,X,conjugate,Affine.negY,E,curve]
  field_simp [P.regular]
  ring

theorem conjugate_log {a d : K} (dn : d≠0) (kn : a^3+d≠0) (P : Chart a d)
    (l : (E a d).Point →+ K) : l (mark dn kn (conjugate P))= -l (mark dn kn P) := by
  have triple := congrArg l (base_three dn kn)
  simp only [map_nsmul,map_zero,nsmul_eq_mul] at triple
  have z := (mul_eq_zero.mp triple).resolve_left (by norm_num)
  simp [mark,conjugate_image,map_sub,z]

#print axioms base_three
#print axioms conjugate_log

/-- The two coordinates of the elliptic map in the original sextic coordinates. -/
def rawX (a d u : K) := d*u/(u+a)^2
def rawY (a d u t : K) := d*(t+a^3)/(u+a)^3

omit [CharZero K]

theorem raw_chart {a d : K} (P : Chart a d) (sn : P.s≠0) :
    X P=rawX a d (1/P.s) ∧ Y P=rawY a d (1/P.s) (P.t/P.s^3) := by
  have en : 1/P.s+a=(1+a*P.s)/P.s := by field_simp
  unfold X Y U rawX rawY
  rw [en]
  constructor <;> field_simp [P.regular,sn]

/-- Reciprocal charts give the identical elliptic map after Weierstrass
scaling by a². The point (0,d/a⁶) goes to (0,d) under the same change. -/
theorem reciprocal_image {a d u t : K} (an : a≠0) (un : u≠0) (tn : t≠0)
    (reg : u+a≠0) (eq : t*(t+a^3)=u^3*(t+(a^3+d))) :
    a^4*rawX (1/a) (d/a^6) (1/u)=rawX a d u ∧
    a^6*rawY (1/a) (d/a^6) (1/u) ((a^3+d)/(a^3*t))=rawY a d u t ∧
    a^6*(d/a^6)=d := by
  have e : 1/u+1/a=(u+a)/(u*a) := by field_simp; ring
  unfold rawX rawY
  rw [e]
  refine ⟨?_,?_,by field_simp⟩
  · field_simp [an,un,reg]
  · field_simp [an,un,tn,reg]
    linear_combination -d*eq

theorem rescale_image {a d u t c : K} (cn : c≠0) :
    rawX (c*a) (c^3*d) (c*u)=c^2*rawX a d u ∧
    rawY (c*a) (c^3*d) (c*u) (c^3*t)=c^3*rawY a d u t := by
  unfold rawX rawY
  rw [←mul_add,mul_pow,mul_pow,mul_pow,←mul_add]
  by_cases un : u+a=0
  · simp [un]
  · constructor <;> field_simp [cn,un]

/-- Hyperelliptic conjugation gives Weierstrass negation before the fixed
translation. Consequently the two translated logs differ by sign. -/
theorem involution_image {a d u t : K} (reg : u+a≠0) :
    rawY a d u (u^3-a^3-t)= -rawY a d u t-3*a*rawX a d u+d := by
  unfold rawX rawY
  field_simp [reg]
  ring

#print axioms raw_chart
#print axioms reciprocal_image
#print axioms rescale_image
#print axioms involution_image
#print axioms formal_w
#print axioms discriminant
#print axioms image_eq
#print axioms at_origin
#print axioms ofRow
#print axioms translated_point
#print axioms parameter
#print axioms differential_denominator

end OMA.SemiMagicCubes.WholeSquareSexticEllipticMark

