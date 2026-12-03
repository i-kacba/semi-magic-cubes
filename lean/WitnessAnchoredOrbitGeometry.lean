import WitnessAnchoredOrbit
import WitnessRankTwoGap

/-! The projective recurrence realizes the affine third-intersection formulas. -/

namespace OMA.WitnessAnchoredOrbit

open OMA.WitnessRankTwoGap (value direction shift linear quadratic tangentDirection
  tangent_factor secant_factor)

def affine (P : Triple ℚ) : ℚ × ℚ := (P.1/P.2.2, P.2.1/P.2.2)
def flip (P : ℚ × ℚ) : ℚ × ℚ := (-P.2, -P.1)

theorem flip_preserves (P : ℚ × ℚ) : value (1,1) (flip P) = value (1,1) P := by
  unfold value flip
  ring

theorem tangent_matches {y x : ℚ} (h : (tangent y x).2.2 ≠ 0) :
    some (affine (tangent y x)) = (OMA.WitnessRankTwoGap.tangent (1,1) (y,x)).map flip := by
  let d := (x^2)^3-(y^2)^3
  have hd : d ≠ 0 := h
  have he : value (1,1) (tangentDirection (1,1) (y,x)) = d := by
    simp [value, tangentDirection, d]
  have hq : quadratic (1,1) (y,x) (tangentDirection (1,1) (y,x)) =
      3*(y*(x^2)^2-x*(y^2)^2) := by simp [quadratic, tangentDirection]
  simp only [OMA.WitnessRankTwoGap.tangent, he, if_neg hd, hq, Option.map_some]
  apply congrArg some
  apply Prod.ext <;> simp only [affine, tangent, flip, tangentDirection, shift, one_mul] <;>
    change _ / d = _ <;> field_simp <;> ring

theorem secant_matches {y x : ℚ} {P : Triple ℚ} (hT : P.2.2 ≠ 0)
    (h : (secant y x P).2.2 ≠ 0) :
    some (affine (secant y x P)) = (OMA.WitnessRankTwoGap.secant (1,1) (y,x) (affine P)).map flip := by
  rcases P with ⟨Y,X,T⟩
  change T ≠ 0 at hT
  let A := Y-y*T
  let B := X-x*T
  let d := A^3-B^3
  let s := 3*(y^2*A-x^2*B)
  have hd : d ≠ 0 := h
  have eD : direction (y,x) (affine (Y,X,T)) = (A/T, B/T) := by
    apply Prod.ext <;> simp only [direction, affine] <;> dsimp [A, B] <;> field_simp
  have eV : value (1,1) (A/T,B/T) = d/T^3 := by
    simp [value,div_pow,d,sub_div]
  have eL : linear (1,1) (y,x) (A/T,B/T) = s/T := by
    simp only [linear,one_mul]
    dsimp [s]
    field_simp
  have hp : d/T^3 ≠ 0 := div_ne_zero hd (pow_ne_zero 3 hT)
  simp only [OMA.WitnessRankTwoGap.secant,eD,eV,eL,if_neg hp,Option.map_some]
  apply congrArg some
  apply Prod.ext
  · change (-x*d-s*T*B)/d = -(x+(s/T/(d/T^3))*(B/T))
    field_simp
    ring
  · change (-y*d-s*T*A)/d = -(y+(s/T/(d/T^3))*(A/T))
    field_simp
    ring

def rescale {R : Type} [CommRing R] (d : R) (P : Triple R) : Triple R :=
  (d*P.1, d*P.2.1, d*P.2.2)

theorem secant_rescale {R : Type} [CommRing R] (d y x : R) (P : Triple R) :
    secant y x (rescale d P) = rescale (d^3) (secant y x P) := by
  apply Prod.ext
  · simp only [secant, rescale]
    ring
  · apply Prod.ext
    · simp only [secant, rescale]
      ring
    · simp only [secant, rescale]
      ring

theorem affine_rescale {d : ℚ} (hd : d ≠ 0) (P : Triple ℚ) :
    affine (rescale d P) = affine P := by
  simp [affine,rescale,mul_div_mul_left _ _ hd]

end OMA.WitnessAnchoredOrbit

#print axioms OMA.WitnessAnchoredOrbit.flip_preserves
#print axioms OMA.WitnessAnchoredOrbit.tangent_matches
#print axioms OMA.WitnessAnchoredOrbit.secant_matches
#print axioms OMA.WitnessAnchoredOrbit.secant_rescale
#print axioms OMA.WitnessAnchoredOrbit.affine_rescale
