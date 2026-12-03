import WholeSquareScoreSumRatio
import WholeSquareScoreSexticLift
import WholeSquareSpectralFinitenessBridge

/-! A single genus-two finiteness input in the positive scalar criterion. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreSingleDenominator

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareScoreSumRatio (parameterOf finite_from_rectangle_menu)
open WholeSquareScoreSexticLift (rectangle_finite)
open WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)
open WholeSquareSpectralDenominator (first second)

theorem finite_menu (F : SmoothSexticFiniteness) {R : Set ℚ} (fin : R.Finite) :
    {g∈candidates | parameterOf g∈R}.Finite :=
  finite_from_rectangle_menu F (rectangle_finite F) fin

theorem bounded_slice (F : SmoothSexticFiniteness) (b : ℕ) :
    {g∈candidates | (parameterOf g).den≤b}.Finite := by
  apply (finite_menu F (WholeSquareCrossedTaxicab.smallRationals_finite b)).subset
  rintro g ⟨hg,hb⟩
  obtain ⟨pos,small,_⟩ := WholeSquareScoreSumRatio.grid_parameter hg
  exact ⟨hg,pos,small,hb⟩

theorem finite_iff_uniform_denominator (F : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ b : ℕ, ∀ g∈candidates, (parameterOf g).den≤b :=
  WholeSquareScoreSumRatio.finite_iff_denominator_bound F
    (WholeSquareScoreSexticLift.transversal_finiteness F)

def minimumDenominator (g : Grid ℤ) :=
  min (parameterOf g).den (min (first g).den (second g).den)

theorem finite_iff_uniform_minimum (F : SmoothSexticFiniteness) :
    candidates.Finite ↔ ∃ b : ℕ, ∀ g∈candidates, minimumDenominator g≤b := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (h.image minimumDenominator).bddAbove
    exact ⟨b,fun g hg => hb ⟨g,hg,rfl⟩⟩
  · rintro ⟨b,hb⟩
    have fa := bounded_slice F b
    have fs := WholeSquareSpectralFinitenessBridge.finite_small_denominator F (rectangle_finite F) b
    apply (fa.union fs).subset
    intro g hg
    rcases min_le_iff.mp (hb g hg) with h | h
    · exact Or.inl ⟨hg,h⟩
    · exact Or.inr ⟨hg,h⟩

#print axioms finite_menu
#print axioms bounded_slice
#print axioms finite_iff_uniform_denominator
#print axioms finite_iff_uniform_minimum
end OMA.SemiMagicCubes.WholeSquareScoreSingleDenominator
