import WitnessTripleContact

/-! Exact branch computations for the cyclic completion of Euler's parameter plane. -/
namespace OMA.SemiMagicCubes.WholeSquareEulerCubicSurface

open OMA.WitnessTripleContact

section Branch
variable {K : Type*} [CommRing K]

def A (t : K) := 17*t^3+129*t^2+69*t+1
def B (t : K) := -3*(t-1)^3
def C (t : K) := 3*t^3+27*t^2-9*t-21
def D (t : K) := -(t-1)^3

def F (t z : K) := A t*z^3+B t*z^2+C t*z+D t

def Q (t z : K) := 3*t*z^2+t-1

def cubicDisc (a b c d : K) :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

def G (t : K) := t^7+17*t^6+147*t^5+865*t^4+2876*t^3+3390*t^2+1429*t+23

def H (t : K) := 64*t^6+624*t^5+1644*t^4+403*t^3+195*t^2-15*t+1

def J (z : K) := 3*z^4-2*z^3+6*z^2+1

theorem form_grouped (t z : K) :
    F t z=54*t^2*z^3+18*t*(t+2)^2*z^3+6*(t+2)^2*(t-1)*z-(t-1)^3*(1+z)^3 := by
  simp only [F,A,B,C,D]
  ring

/-- Elimination of the double-cover variable from the missing-cell calculation. -/
theorem square_relation_branch (t z y : K) (h : 3*y^2=Q t z) :
    (3*t*z-(t+2)*y)^3+(3*t*z+(t+2)*y)^3
      -(t-1)^3*t*(1+z)^3=t*F t z := by
  rw [form_grouped]
  unfold Q at h
  linear_combination 6*t*(t+2)^2*z*h

theorem first_ruling (t : K) :
    cubicDisc (A t) (B t) (C t) (D t)=-1728*(t-1)^3*(2*t+1)^2*G t := by
  simp only [cubicDisc,A,B,C,D,G]
  ring

theorem second_ruling (z : K) :
    cubicDisc (17*z^3-3*z^2+3*z-1) (129*z^3+9*z^2+27*z+3)
      (69*z^3-9*z^2-9*z-3) (z^3+3*z^2-21*z+1) =
      629856*z^3*(3*z+1)*(3*z^2+1)^2*J z := by
  simp only [cubicDisc,J]
  ring

/-- Resultant with Q, using the constant and linear terms after reduction by Q. -/
theorem intersection_resultant (t : K) :
    (3*t)*((3*t)*D t-B t*(t-1))^2+(t-1)*((3*t)*C t-A t*(t-1))^2 =
      (t-1)^3*H t := by
  simp only [A,B,C,D,H]
  ring

theorem node_jet (x z : K) :
    F (1+x) z=54*x*z+(36+3*x)*x^2*z+(216+378*x+180*x^2+17*x^3)*z^3
      -x^3*(1+3*z^2) := by
  simp only [F,A,B,C,D]
  ring

theorem node_tangent_chart (v z : K) :
    F (1+z*v) z=z^2*(54*v+216*z
      +(36+3*z*v)*z*v^2+(378+180*z*v+17*(z*v)^2)*z^2*v
      -z*v^3*(1+3*z^2)) ∧
    Q (1+z*v) z=z*(v+3*z+3*z^2*v) := by
  constructor
  · rw [node_jet]
    ring
  · unfold Q
    ring

/-- Restricted form at the two base directions at infinity. -/
theorem isotropic_direction (t z : K) (h : 3*z^2+1=0) :
    3*F t z=-8*z*(t+2)^3 := by
  simp only [F,A,B,C,D]
  linear_combination ((17*t^3+129*t^2+69*t+1)*z-3*(t-1)^3)*h

theorem minus_two (z : K) : F (-2) z=27*(3*z+1)*(3*z^2+1) := by
  simp only [F,A,B,C,D]
  ring

theorem finite_tangent_cone (p q z : K) (hp : p^3=1) :
    54*(3*p*q^2-6*p^2*q*z)*z+216*z^3=54*z*(4*z^2-6*p^2*q*z+3*p*q^2) ∧
    (-6*p^2)^2-4*4*(3*p)=-12*p := by
  constructor
  · ring
  · linear_combination 36*p*hp

end Branch

theorem half_fiber (z : ℚ) :
    F (-1/2) z=(-27/8)*(z-1)^3 ∧
    (3*17*(-1/2:ℚ)^2+2*129*(-1/2)+69)
      -9*(-1/2-1)^2+(9*(-1/2)^2+54*(-1/2)-9)-3*(-1/2-1)^2 = -108 := by
  constructor
  · simp only [F,A,B,C,D]
    ring
  · norm_num

theorem boundary_discriminants :
    cubicDisc (1:ℤ) 3 (-21) 1=39744 ∧
    cubicDisc (17:ℤ) (-3) 3 (-1)=-6912 ∧
    cubicDisc (17:ℤ) 129 69 1=51018336 := by
  decide +kernel

theorem special_values :
    G (0:ℚ)=23 ∧ G (1:ℚ)=8748 ∧ G (-1/2:ℚ)=-19683/128 ∧
    H (0:ℚ)=1 ∧ H (1:ℚ)=2916 ∧ H (-1/2:ℚ)=729/8 ∧
    J (0:ℚ)=1 ∧ J (-1/3:ℚ)=16/9 := by
  norm_num [G,H,J]

private def mulCoeff (a b : List (ZMod 5)) (i : ℕ) : ZMod 5 :=
  ((List.range (i+1)).map fun j => a.getD j 0 * b.getD (i-j) 0).sum

private def deriv (a : List (ZMod 5)) : List (ZMod 5) :=
  (List.range (a.length-1)).map fun i => (i+1 : ℕ) * a.getD (i+1) 0

private def bezout (a u v : List (ZMod 5)) : Prop :=
  a.getD (a.length-1) 0 ≠ 0 ∧
  ∀ i : Fin (max (a.length+u.length-1) (a.length+v.length-2)),
    mulCoeff u a i + mulCoeff v (deriv a) i= if i.val=0 then 1 else 0

private instance (a u v : List (ZMod 5)) : Decidable (bezout a u v) := by
  unfold bezout
  infer_instance

/-- Coefficient certificates for squarefreeness in the finite exceptional-fibre tests. -/
theorem squarefree_certificates :
    bezout [23,1429,3390,2876,865,147,17,1] [2,-2,0,2,-2,-2] [0,2,2,-1,1,2,1] ∧
    bezout [1,-15,195,403,1644,624,64] [1,0,-1,2,-2] [-1,-1,1,-2,0,2] ∧
    bezout [1,0,6,-2,3] [1,1,-2] [2,-1,-2,-2] := by
  decide +kernel

/-- The actual corner secants yield the compact form with its cube scaling. -/
theorem raw_branch {p q : ℚ} (hq : q≠0) (hm : mE p q≠0) (ht : mE p q^3≠1) :
    let m := mE p q
    let t := m^3
    let z := (1-p*m)/(3*q*m)
    (uE p q^3+sE p q^3-aE p q^3)*(t-1)^3=(3*q*m)^3*F t z := by
  let m := mE p q
  let t := m^3
  let z := (1-p*m)/(3*q*m)
  let y := (p-m^2)/(3*q)
  let a := aE p q
  let c := cE p q
  let d := dE p q
  let e : ℚ := 6*q
  have en : e≠0 := mul_ne_zero (by norm_num) hq
  have mn : m≠0 := hm
  have tn : t-1≠0 := sub_ne_zero.mpr ht
  have ha : 2*a=e*m*(1+z) := by
    dsimp [a,aE,e,z,m]
    field_simp [hq,hm]; ring
  have hc : 2*c=e*(1+y) := by
    dsimp [c,cE,e,y,m]
    field_simp [hq]; ring
  have hd : 2*d=e*(1-y) := by
    dsimp [d,dE,e,y,m]
    field_simp [hq]; ring
  have quad : 3*y^2=Q t z := by
    have eq : m=p^2+3*q^2 := rfl
    have r : (p-m^2)^2-m*(1-p*m)^2-3*q^2*(m^3-1)=0 := by
      linear_combination (m^3-1)*eq
    unfold Q
    dsimp only [y,t,z]
    rw [show (3*m^3)*((1-p*m)/(3*q*m))^2=m*(1-p*m)^2/(3*q^2) by
      field_simp [hq,mn]]
    rw [show 3*((p-m^2)/(3*q))^2=(p-m^2)^2/(3*q^2) by
      field_simp [hq]]
    field_simp [hq]
    linear_combination r
  have hcd : c+d=e := (ellipse_sums p q).2
  have hab : aE p q+bE p q=m*e := by rw [← hcd]; exact (ellipse_sums p q).1
  have base (x : ℚ) :
      (-chordY a x (-bE p q) (-(e-x)))*(t-1) =
        -x*(t-1)+3*(m*a^2-x^2)/e := by
    unfold chordY lam
    rw [show -(e-x)-x=-e by ring,show -bE p q-a=-(m*e) by dsimp [a]; linarith [hab],
      show (-e)^3-(-(m*e))^3=e^3*(t-1) by dsimp [t]; ring]
    field_simp [en,tn]; ring
  have hu : uE p q*(t-1)=-c*(t-1)+3*(m*a^2-c^2)/e := by
    change (-chordY a c (-bE p q) (-d))*(t-1)=_
    simpa only [show e-c=d by linarith [hcd]] using base c
  have hs : sE p q*(t-1)=-d*(t-1)+3*(m*a^2-d^2)/e := by
    change (-chordY a d (-bE p q) (-c))*(t-1)=_
    simpa only [show e-d=c by linarith [hcd]] using base d
  have reduce (w : ℚ) (hw : 3*w^2=Q t z) :
      2*(-(e*(1+w)/2)*(t-1)+3*(m*(e*m*(1+z)/2)^2-(e*(1+w)/2)^2)/e)
        =e*(3*t*z-(t+2)*w) := by
    calc
      _ = e*(-(1+w)*(t-1)+(3/2)*(t*(1+z)^2-(1+w)^2)) := by
        dsimp only [t]
        field_simp [en]
      _ = _ := by
        unfold Q at hw
        linear_combination -(e/2)*hw
  have hu' : 2*(uE p q*(t-1))=e*(3*t*z-(t+2)*y) := by
    rw [hu,show a=e*m*(1+z)/2 by linarith only [ha],
      show c=e*(1+y)/2 by linarith only [hc]]
    exact reduce y quad
  have hs' : 2*(sE p q*(t-1))=e*(3*t*z+(t+2)*y) := by
    rw [hs,show a=e*m*(1+z)/2 by linarith only [ha],
      show d=e*(1-y)/2 by linarith only [hd],show 1-y=1+(-y) by ring]
    simpa only [mul_neg,sub_neg_eq_add] using reduce (-y) (by simpa only [neg_sq] using quad)
  change _*(t-1)^3=(3*q*m)^3*F t z
  calc
    _ = (uE p q*(t-1))^3+(sE p q*(t-1))^3-(aE p q*(t-1))^3 := by ring
    _ = _ := by
      rw [show uE p q*(t-1)=e*(3*t*z-(t+2)*y)/2 by linarith only [hu'],
        show sE p q*(t-1)=e*(3*t*z+(t+2)*y)/2 by linarith only [hs'],
        show aE p q=e*m*(1+z)/2 by linarith only [ha]]
      have hh := square_relation_branch t z y quad
      dsimp only [e,t] at hh ⊢
      linear_combination (3*q)^3*hh

section Plane
variable {K : Type*} [CommRing K]

/-- Homogenization in both rulings, in order (t, z). -/
def bihom (a b u v : K) :=
  (17*a^3+129*a^2*b+69*a*b^2+b^3)*u^3-3*(a-b)^3*u^2*v+
  (3*a^3+27*a^2*b-9*a*b^2-21*b^3)*u*v^2-(a-b)^3*v^3

def planeForm (p q r : K) :=
  let m := p^2+3*q^2
  bihom (m^3) (r^6) (r^3-p*m) (3*q*m)

theorem plane_infinity (p q : K) :
    planeForm p q 0=(p^2+3*q^2)^12*(17*(-p)^3-3*(-p)^2*(3*q)+3*(-p)*(3*q)^2-(3*q)^3) := by
  simp only [planeForm,bihom]
  ring

/-- Two successive blowup charts over either isotropic point at infinity. -/
theorem infinity_charts (p r u m : K) :
    bihom ((r*u)^3) (r^6) (r^3-p*(r*u)) (3*r*u)=
      r^12*bihom (u^3) (r^3) (r^2-p*u) (3*u) ∧
    bihom ((r*m)^3) (r^3) (r^2-p*(r*m)) (3*(r*m))=
      r^12*bihom (m^3) 1 (r-p*m) (3*m) := by
  simp only [bihom]
  constructor <;> ring

end Plane

theorem affine_plane_factor {m p q : ℚ} (hq : q≠0) (hm : m≠0) :
    bihom (m^3) 1 (1-p*m) (3*q*m)=(3*q*m)^3*F (m^3) ((1-p*m)/(3*q*m)) := by
  simp only [bihom,F,A,B,C,D]
  field_simp [hq,hm]
  ring

/-- The projective rational maps to the two ruling coordinates have exactly
the two simultaneous isotropic points and the three finite unit points as bases. -/
theorem ruling_base_locus {K : Type*} [Field K] [CharZero K] (p q r : K) :
    let m := p^2+3*q^2
    ((m=0 ∧ r^2=0) ↔ (r=0 ∧ m=0)) ∧
    ((r^3-p*m=0 ∧ 3*q*m=0) ↔ (r=0 ∧ m=0) ∨ (q=0 ∧ r^3=p^3)) := by
  dsimp only
  constructor
  · simp [pow_eq_zero_iff, and_comm]
  · have a : (3:K)≠0 := by norm_num
    constructor
    · rintro ⟨eq,h⟩
      rcases mul_eq_zero.mp h with h | h
      · have q0 := (mul_eq_zero.mp h).resolve_left a
        exact Or.inr ⟨q0, by simpa [q0,pow_succ,mul_comm] using sub_eq_zero.mp eq⟩
      · exact Or.inl ⟨by simpa [h] using eq,h⟩
    · rintro (⟨r0,m0⟩ | ⟨q0,eq⟩)
      · simp [r0,m0]
      · simp [q0,eq,pow_succ,mul_comm]

/-- Canonical square check on the plane model in the total-transform basis. -/
theorem plane_canonical_square :
    (15:ℤ)^2-2*(7^2+7^2+1^2)-3*(1^2+1^2)=21 ∧ 3*(21:ℤ)=63 := by
  decide +kernel

/-- Log discrepancies on the product model, with the boundary weights scaled by six. -/
theorem product_canonical_corrections :
    (6:ℤ)+5-(2*4+3)=0 ∧ (6:ℤ)-(5+4+3)=-6 ∧
    (2:ℤ)*6*1-3=9 ∧ 6*(9:ℤ)=54 := by decide +kernel

#print axioms square_relation_branch
#print axioms first_ruling
#print axioms second_ruling
#print axioms intersection_resultant
#print axioms node_tangent_chart
#print axioms isotropic_direction
#print axioms minus_two
#print axioms finite_tangent_cone
#print axioms half_fiber
#print axioms boundary_discriminants
#print axioms special_values
#print axioms squarefree_certificates
#print axioms raw_branch
#print axioms plane_infinity
#print axioms infinity_charts
#print axioms affine_plane_factor
#print axioms ruling_base_locus
#print axioms plane_canonical_square
#print axioms product_canonical_corrections

end OMA.SemiMagicCubes.WholeSquareEulerCubicSurface
