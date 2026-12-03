import ResearchClaims

/-! The signed determinant of two secants of the row product. -/
namespace OMA.SemiMagicCubes.WholeSquareRowProduct

open ResearchClaims

def t (g : Grid ℤ) (i : Fin 3) : ℤ := g i 0 ^ 3

def r (g : Grid ℤ) (i : Fin 3) : ℤ := g i 0 * g i 1 * g i 2

def J (g : Grid ℤ) : ℤ :=
  (t g 2 - t g 0) * (r g 1 - r g 0) - (t g 1 - t g 0) * (r g 2 - r g 0)

end OMA.SemiMagicCubes.WholeSquareRowProduct
