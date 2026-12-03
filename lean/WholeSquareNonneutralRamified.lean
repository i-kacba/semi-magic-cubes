import Mathlib

namespace OMA.SemiMagicCubes.WholeSquareNonneutral

/-- Cross multiplication in the first ramified residue chart, modulo (1-ω)². -/
theorem ramified_first {R : Type*} [CommRing R] {e a b k : R} (nil : e^2=0)
    (digit : k*(b-a)=-(a+b)) :
    (b-a-e*b)*(1-k*e)=b-a+e*a := by
  linear_combination k*b*nil - e*digit

/-- After removing one factor of 1-ω from the second chart, the two unit expansions
are A-e t and A+e t. The unit digit satisfies k A = 2t = -t in the residue field. -/
theorem ramified_second {R : Type*} [CommRing R] {e a t k : R} (nil : e^2=0)
    (digit : k*a=2*t) : (a+e*t)*(1-k*e)=a-e*t := by
  linear_combination -k*t*nil -e*digit

theorem ramified_chart_identity {F : Type*} [Field F] {w a b t : F}
    (h : w^2+w+1=0) (diff : b-a=3*t) :
    let e := 1-w
    (b-w*a)=e*(a-w^2*e*t) ∧ (a-w*b)=e*(b+w^2*e*t) := by
  dsimp only
  have hh : w^2*(1-w)^2 = -3 := by linear_combination (w^2-3*w+3)*h
  constructor
  · linear_combination diff + t*hh
  · linear_combination -diff - t*hh

/-- Cubing kills the first ramified digit; the inversion and product signs are exact. -/
theorem ramified_unit_product {R : Type*} [CommRing R] {e : R} (nil : e^2=0) (k l : R) :
    (1-k*e)*(1-l*e)=1-(k+l)*e := by linear_combination k*l*nil

#print axioms ramified_first
#print axioms ramified_second
#print axioms ramified_chart_identity
#print axioms ramified_unit_product
end OMA.SemiMagicCubes.WholeSquareNonneutral

