import WitnessRankTwoGap

/-! Product projection and the exact affine secant and tangent recurrence. -/

namespace OMA.WitnessProductProjection

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (direction shift)

def curve (A B : ℚ) (P : Point) : ℚ := P.1*(A-P.1)*(B-P.1)-P.2^3
def derivative (A B x : ℚ) : ℚ := 3*x^2-2*(A+B)*x+A*B
def linear (A B : ℚ) (P d : Point) : ℚ := derivative A B P.1*d.1-3*P.2^2*d.2
def quadratic (A B : ℚ) (P d : Point) : ℚ := (3*P.1-A-B)*d.1^2-3*P.2*d.2^2
def cubic (d : Point) : ℚ := d.1^3-d.2^3
def tangentDirection (A B : ℚ) (P : Point) : Point := (3*P.2^2,derivative A B P.1)

theorem line_polynomial (A B : ℚ) (P d : Point) (t : ℚ) :
    curve A B (shift P d t)-curve A B P =
      t*linear A B P d + t^2*quadratic A B P d + t^3*cubic d := by
  unfold curve shift linear quadratic cubic derivative
  ring

theorem secant_factor {A B : ℚ} {P R : Point}
    (h : curve A B P=curve A B R) (t : ℚ) :
    curve A B (shift P (direction P R) t)-curve A B P =
      t*(t-1)*(cubic (direction P R)*t-linear A B P (direction P R)) := by
  have hv : shift P (direction P R) 1=R := by
    rcases P with ⟨x,y⟩
    rcases R with ⟨u,v⟩
    simp [shift,direction]
  have hc := line_polynomial A B P (direction P R) 1
  rw [hv,h,sub_self] at hc
  norm_num at hc
  rw [line_polynomial]
  linear_combination -t^2*hc

theorem tangent_factor (A B : ℚ) (P : Point) (t : ℚ) :
    curve A B (shift P (tangentDirection A B P) t)-curve A B P =
      t^2*(quadratic A B P (tangentDirection A B P)+t*cubic (tangentDirection A B P)) := by
  have h : linear A B P (tangentDirection A B P)=0 := by unfold linear tangentDirection; ring
  rw [line_polynomial,h]
  ring

def secant (A B : ℚ) (P R : Point) : Option Point :=
  let d := direction P R
  if cubic d=0 then none else some (shift P d (linear A B P d / cubic d))

def tangent (A B : ℚ) (P : Point) : Option Point :=
  let d := tangentDirection A B P
  if cubic d=0 then none else some (shift P d (-quadratic A B P d / cubic d))

def third (A B : ℚ) (P R : Point) : Option Point :=
  if P=R then tangent A B P else secant A B P R

theorem third_on_curve {A B : ℚ} {P R W : Point}
    (hp : curve A B P=0) (hr : curve A B R=0)
    (hw : third A B P R=some W) : curve A B W=0 := by
  by_cases he : P=R
  · subst R
    let d := tangentDirection A B P
    let t := -quadratic A B P d / cubic d
    rw [third,if_pos rfl] at hw
    change (if cubic d=0 then none else some (shift P d t))=some W at hw
    by_cases hd : cubic d=0
    · simp [hd] at hw
    have ew : shift P d t=W := by simpa [hd] using hw
    have ht : t*cubic d = -quadratic A B P d := by dsimp [t]; field_simp
    rw [← ew]
    have e : curve A B (shift P d t)-curve A B P =
        t^2*(quadratic A B P d+t*cubic d) := tangent_factor A B P t
    rw [hp,ht,add_neg_cancel,mul_zero,sub_zero] at e
    exact e
  · let d := direction P R
    let t := linear A B P d / cubic d
    rw [third,if_neg he] at hw
    change (if cubic d=0 then none else some (shift P d t))=some W at hw
    by_cases hd : cubic d=0
    · simp [hd] at hw
    have ew : shift P d t=W := by simpa [hd] using hw
    have ht : cubic d*t = linear A B P d := by dsimp [t]; field_simp
    rw [← ew]
    have e : curve A B (shift P d t)-curve A B P =
        t*(t-1)*(cubic d*t-linear A B P d) := secant_factor (hp.trans hr.symm) t
    rw [hp,ht,sub_self,mul_zero,sub_zero] at e
    exact e

/-- The direction (1,1) is the line through the rational point at infinity. -/
def viaInfinity (A B : ℚ) (P : Point) : Option Point :=
  let d : Point := (1,1)
  let q := quadratic A B P d
  if q=0 then none else some (shift P d (-linear A B P d / q))

theorem viaInfinity_on_curve {A B : ℚ} {P W : Point}
    (hp : curve A B P=0) (hw : viaInfinity A B P=some W) : curve A B W=0 := by
  let d : Point := (1,1)
  let t := -linear A B P d / quadratic A B P d
  change (if quadratic A B P d=0 then none else some (shift P d t))=some W at hw
  by_cases hd : quadratic A B P d=0
  · simp [hd] at hw
  have ew : shift P d t=W := by simpa [hd] using hw
  have ht : t*quadratic A B P d = -linear A B P d := by dsimp [t]; field_simp
  have hn : cubic d=0 := by norm_num [cubic,d]
  have he := line_polynomial A B P d t
  rw [hp,hn,sub_zero,mul_zero,add_zero] at he
  rw [← ew,he]
  linear_combination t*ht

def infinityTangent (A B : ℚ) : Point :=
  let u := (A+B)/3
  let x := -u^3/(A*B-3*u^2)
  (x,x-u)

theorem infinityTangent_on_curve {A B : ℚ}
    (hn : A*B-3*((A+B)/3)^2 ≠ 0) : curve A B (infinityTangent A B)=0 := by
  let u := (A+B)/3
  let x := -u^3/(A*B-3*u^2)
  have hX : (A*B-3*u^2)*x = -u^3 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (show A*B-3*u^2 ≠ 0 from hn)
  have hU : 3*u=A+B := by dsimp [u]; ring
  change x*(A-x)*(B-x)-(x-u)^3 = 0
  linear_combination hX+x^2*hU

def advance (A B : ℚ) (L : List Point) : List Point :=
  (infinityTangent A B :: (L ++ L.filterMap (viaInfinity A B) ++
    L.flatMap fun p => L.filterMap (third A B p))).eraseDups

theorem mem_advance {A B : ℚ} {L : List Point} {w : Point} :
    w ∈ advance A B L ↔ w = infinityTangent A B ∨ w ∈ L ∨
      (∃ p ∈ L, viaInfinity A B p = some w) ∨
      (∃ p ∈ L, ∃ q ∈ L, third A B p q = some w) := by
  simp [advance,List.mem_eraseDups,List.mem_filterMap,List.mem_flatMap]

theorem advance_on_curve {A B : ℚ} {L : List Point}
    (ht : A*B-3*((A+B)/3)^2 ≠ 0) (hL : ∀ p ∈ L, curve A B p=0) :
    ∀ w ∈ advance A B L, curve A B w=0 := by
  intro w hw
  rcases mem_advance.mp hw with rfl | hw | ⟨p,hp,e⟩ | ⟨p,hp,q,hq,e⟩
  · exact infinityTangent_on_curve ht
  · exact hL _ hw
  · exact viaInfinity_on_curve (hL _ hp) e
  · exact third_on_curve (hL _ hp) (hL _ hq) e

theorem projection {A B e r h : ℚ} (hr : A-e^3=r^3) (hh : B-e^3=h^3) :
    curve A B (e^3,e*r*h)=0 := by
  change e^3*(A-e^3)*(B-e^3)-(e*r*h)^3=0
  rw [hr,hh]
  ring

theorem lift_product {A B X T e r h : ℚ} (hC : curve A B (X,T)=0)
    (he : e^3=X) (hr : r^3=A-X) (hh : h^3=B-X) : T=e*r*h := by
  apply (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective
  change T^3=(e*r*h)^3
  have hc : X*(A-X)*(B-X)=T^3 := sub_eq_zero.mp hC
  rw [← hc,← hr,← hh,← he]
  ring

end OMA.WitnessProductProjection

#print axioms OMA.WitnessProductProjection.line_polynomial
#print axioms OMA.WitnessProductProjection.secant_factor
#print axioms OMA.WitnessProductProjection.tangent_factor
#print axioms OMA.WitnessProductProjection.third_on_curve
#print axioms OMA.WitnessProductProjection.viaInfinity_on_curve
#print axioms OMA.WitnessProductProjection.infinityTangent_on_curve
#print axioms OMA.WitnessProductProjection.mem_advance
#print axioms OMA.WitnessProductProjection.advance_on_curve
#print axioms OMA.WitnessProductProjection.projection
#print axioms OMA.WitnessProductProjection.lift_product
