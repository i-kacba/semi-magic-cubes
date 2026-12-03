import WholeSquareAffineMinorExact
import WholeSquareAffineMinorUnitHeight

/-! The exact affine mixed-minor divisibility and coefficient-one
archimedean estimate on primitive full grids. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorUnitGrid

open ResearchClaims
open WholeSquarePrimitiveFiniteness (candidates)

/-- A positive common divisor of the root differences gives a strict
height bound with coefficient one on every primitive full grid. -/
theorem grid_height {g : Grid ℤ} (hg : g ∈ candidates) {D : ℤ} (dp : 0 < D)
    (common : ∀ i j, D ∣ g i j-g 0 0) :
    (g 2 2)^2 < ((g 2 2-g 0 0)/D)^3 := by
  have width : g 2 2-g 0 0 = D*((g 2 2-g 0 0)/D) :=
    (Int.mul_ediv_cancel' (common 2 2)).symm
  exact WholeSquareAffineMinorUnitHeight.squared_of_exact_credit hg.1 dp width
    (WholeSquareAffineMinorExact.grid_credit hg common)

#print axioms grid_height

end OMA.SemiMagicCubes.WholeSquareAffineMinorUnitGrid
