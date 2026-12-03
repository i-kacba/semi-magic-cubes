import WholeSquareTieEllipticPair
import WholeSquareCofactorContentSplit

/-! The remaining uniform cubic cofactor estimate after low-rank finiteness. -/
namespace OMA.SemiMagicCubes.WholeSquareOutsidePlane

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareSixShiftShared (cells)
open WholeSquareSixShiftGlobal (Plane)
open WholeSquareTieEllipticPair (sumSurface productSurface finite_plane_of_sextics)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquareDoubleLineCofactorAspect (afterInert)

def low : Set (Grid ℤ) := {g ∈ candidates | ∃ hg : g∈candidates, Plane (cells hg)}
def remaining : Set (Grid ℤ) := candidates \ low

theorem mem_remaining {g : Grid ℤ} (hg : g∈candidates) :
    g ∈ remaining ↔ ¬ Plane (cells hg) := by
  constructor
  · intro h p
    exact h.2 ⟨hg,hg,p⟩
  · intro h
    exact ⟨hg,fun ⟨_,_,p⟩ => h p⟩

theorem finite_iff_remaining_cubic
    (sum0 : (sumSurface 0).Finite) (sum1 : (sumSurface 1).Finite)
    (product : productSurface.Finite) (sextics : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ C : ℤ, ∀ g ∈ remaining, ∃ S : Finset ℕ,
      Eligible g S ∧ afterInert g S ≤ C*(g 2 2)^3 := by
  have lf : low.Finite := finite_plane_of_sextics sum0 sum1 product sextics
  have sub : remaining ⊆ candidates := fun _ h => h.1
  rw [← WholeSquareCofactorContentSplit.finite_iff_uniform_cubic sub]
  constructor
  · exact fun h => h.subset sub
  · intro rf
    apply (lf.union rf).subset
    intro g hg
    by_cases h : g ∈ low
    · exact Or.inl h
    · exact Or.inr ⟨hg,h⟩

#print axioms mem_remaining
#print axioms finite_iff_remaining_cubic
end OMA.SemiMagicCubes.WholeSquareOutsidePlane
