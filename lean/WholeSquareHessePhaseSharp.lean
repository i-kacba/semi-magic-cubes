import WholeSquareSexticPhaseNorm
import WholeSquareFaceNormJoint

/-! Division-free first-order certificates for a sharp local phase profile. -/
namespace OMA.SemiMagicCubes.WholeSquareHessePhaseSharp

open ResearchClaims WholeSquareSexticPhaseNorm
open WholeSquareFaceNormCofactor (faceNorm)

def jet {R : Type} [CommRing R] (z t : R) : Grid R :=
  ![![1,2,3],![1,1,1],![1+t,z*(1+8*t),z^2*(1+27*t)]]

theorem jet_difference {R : Type} [CommRing R] (z t : R) (z3 : z^3=1) :
    even (jet z t)-z*odd (jet z t)=t*(19*z^2-52+21*z) := by
  change 1*1*(z^2*(1+27*t))+2*1*(1+t)+3*1*(z*(1+8*t))
    - z*(1*1*(z*(1+8*t))+2*1*(z^2*(1+27*t))+3*1*(1+t))=_
  linear_combination -2*(1+27*t)*z3

theorem residue_profile :
    let g := jet (5:ZMod 31) 0
    (5:ZMod 31)^2+5+1=0 ∧
    odd g ≠ 0 ∧ even g-odd g≠0 ∧ even g-(5:ZMod 31)^2*odd g≠0 ∧
    (19*(5:ZMod 31)^2-52+21*5)≠0 ∧
    (∀ i j : Fin 3, faceNorm g i j=0 ↔ i=0) ∧
    (∀ i j : Fin 3, g i j≠0) := by
  decide +kernel

/-- After removing the two row contents, the cubes of the complementary
opposite products separate at exactly the first depth of the jet. -/
theorem face_cubes {R : Type*} [CommRing R] {a b c d t x y : R}
    (a3 : a^3=1+t^2*x) (b3 : b^3=1+t^2*y)
    (c3 : c^3=1+t*x) (d3 : d^3=1+t*y) :
    (a*d)^3-(b*c)^3=t*(1-t)*(y-x) := by
  rw [mul_pow,mul_pow,a3,b3,c3,d3]
  ring

#print axioms jet_difference
#print axioms residue_profile
#print axioms face_cubes

end OMA.SemiMagicCubes.WholeSquareHessePhaseSharp
