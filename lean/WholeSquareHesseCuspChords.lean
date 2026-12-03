import Mathlib

/-! Factorization of the finite Hesse triangles and local chord denominators. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseCuspChords

theorem finite_triangles {K : Type*} [CommRing K] (x y z w t : K)
    (hw : w^2+w+1=0) (ht : t^3=1) :
    (x+y+t*z)*(x+w*y+w^2*(t*z))*(x+w^2*y+w*(t*z))=x^3+y^3+z^3-3*t*x*y*z := by
  let u := t*z
  have hw3 : w^3=1 := by linear_combination (w-1)*hw
  have hw4 : w^4=w := by linear_combination w*hw3
  have q : (x+w*y+w^2*u)*(x+w^2*y+w*u)=x^2+y^2+u^2-x*y-x*u-y*u := by
    linear_combination (x*y+x*u+y*u)*hw+(y^2+u^2)*hw3+y*u*hw4
  change (x+y+u)*(x+w*y+w^2*u)*(x+w^2*y+w*u)=_
  rw [mul_assoc,q]
  dsimp [u]; linear_combination z^3*ht

abbrev Grid (K : Type*) := Fin 3 → Fin 3 → K
def col {K : Type*} [CommRing K] (g : Grid K) (j : Fin 3) := g 0 j*g 1 j*g 2 j
def chordCoord {K : Type*} [CommRing K] (g : Grid K) (j : Fin 3) :=
  (g 0 (j+2)^3-g 0 (j+1)^3)*col g j

/-- All nine root equations and all three unreduced chord coordinates. -/
theorem perturbation {K : Type*} [CommRing K] {g : Grid K} {D e : K}
    (b : ∀ i, g i 1^3=g i 0^3+D) (c : ∀ i, g i 2^3=g i 1^3+e) :
    (∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) ∧
    chordCoord g 0=e*col g 0 ∧ chordCoord g 1= -(D+e)*col g 1 ∧ chordCoord g 2=D*col g 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    fin_cases j
    · rfl
    · change g i 1^3+g 0 0^3=g i 0^3+g 0 1^3; rw [b i,b 0]; ring
    · change g i 2^3+g 0 0^3=g i 0^3+g 0 2^3; rw [c i,c 0,b i,b 0]; ring
  · change (g 0 2^3-g 0 1^3)*_=_
    rw [c 0]; ring
  · change (g 0 0^3-g 0 2^3)*_=_
    rw [c 0,b 0]; ring
  · change (g 0 1^3-g 0 0^3)*_=_
    rw [b 0]; ring

/-- Hensel supplies the perturbed roots in the local field in the written example. -/
theorem chord_denominator {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {g : Grid K} {D π : K} (h : ℕ)
    (b : ∀ i, g i 1^3=g i 0^3+D) (c : ∀ i, g i 2^3=g i 1^3+π^h)
    (first : v (col g 0)=1) (next : v (col g 1)=1) (unit : v (D+π^h)=1) :
    v (chordCoord g 1/chordCoord g 0)=(v π^h)⁻¹ := by
  obtain ⟨_,e₀,e₁,_⟩ := perturbation b c
  rw [v.map_div,e₁,e₀,v.map_mul,v.map_mul,v.map_neg,unit,first,next,map_pow]
  simp

#print axioms finite_triangles
#print axioms perturbation
#print axioms chord_denominator
end OMA.SemiMagicCubes.WholeSquareHesseCuspChords
