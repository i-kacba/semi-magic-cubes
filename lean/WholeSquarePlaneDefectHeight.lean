import WholeSquareRectangleDefectHeight
import WholeSquareSixShiftGlobal

/-! Height bounds for the plane of shifted rectangle cube classes. -/
namespace OMA.SemiMagicCubes.WholeSquarePlaneDefectHeight
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSixShiftShared
open WholeSquareRectangleDefectShape (gapGcd)
open WholeSquareRectangleDefectHeight (normalizedSpan)

theorem plane_bounds {g : Grid ℤ} (hg : g∈candidates) (plane : WholeSquareSixShiftGlobal.Plane (cells hg)) :
    gapGcd g < g 2 2^2 ∧ g 2 2^3 ≤ 2*(normalizedSpan g)^3 := by
  obtain ⟨e,f,ne,_,_,same⟩ := WholeSquareSixShiftGlobal.repeated_ratio hg plane
  exact WholeSquareRectangleDefectHeight.repeat_bound hg ne same

theorem no_plane_of_large_gcd {g : Grid ℤ} (hg : g∈candidates) (large : g 2 2^2 ≤ gapGcd g) :
    ¬WholeSquareSixShiftGlobal.Plane (cells hg) := fun plane => (not_lt_of_ge large) (plane_bounds hg plane).1

#print axioms plane_bounds
#print axioms no_plane_of_large_gcd
end OMA.SemiMagicCubes.WholeSquarePlaneDefectHeight
