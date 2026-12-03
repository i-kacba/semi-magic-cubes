import WholeSquareFourMixedClasses
import WholeSquareMixedCubicTransversals

/-! Four mixed positions, with the six-gap cube class required only on
the locus of a repeated same-parity transversal product. -/
namespace OMA.SemiMagicCubes.WholeSquareFourMixedInvariant

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (mixed InMenu SplitCover SexticFiniteness)
open WholeSquareMixedCubicMarks (Flags count)
open WholeSquareMixedCubicGrid (marked)
open WholeSquareMixedCubicBlock (EllipticCosetPairing)
open WholeSquareMixedCubicBlockFour (OrdinateCosetPairing)
open WholeSquareMixedCubicStars (OffTies StarCosetPairing)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquareHessePhaseResultant (evenScore oddScore)
open WholeSquareMixedPhaseInvariant (invariant)
open WholeSquareMixedCubicTransversals (score_rep finite_three)

def scoreInvariant (g : Grid ℤ) : ℚ := ((invariant (evenScore g) (oddScore g) : ℤ) : ℚ)

/-- On tied grids five marks still suffice even if their invariant escapes. -/
theorem finite_four (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (B : OrdinateCosetPairing) (G : StarCosetPairing) (RF : FibreFinite) (SF : ShiftFiniteness)
    {T D : Set ℚ} (ft : T.Finite) (tp : ∀ t∈T, 0<t) (fd : D.Finite) (dp : ∀ d∈D, 0<d) :
    {g ∈ candidates | ∃ f : Flags, marked T g f ∧ 4≤count f ∧
        (OffTies g ∨ InMenu D (scoreInvariant g) ∨ 5≤count f)}.Finite := by
  apply ((WholeSquareFourMixedClasses.finite_four_off_ties C F E B G RF SF ft tp).union
    ((finite_three C F E RF SF fd ft dp tp).union
     (WholeSquareFiveMixedClasses.finite_five C F E RF SF ft tp))).subset
  rintro g ⟨hg,f,m,n,o|d|k⟩
  · exact Or.inl ⟨hg,o,f,m,n⟩
  · exact Or.inr (Or.inl ⟨hg,score_rep hg d,f,m,by omega,Or.inl n⟩)
  · exact Or.inr (Or.inr ⟨hg,f,m,k⟩)

/-- If four mixed labels stay in a fixed menu, every escaping subsequence
must have a repeated score and its score-invariant cube class must escape. -/
theorem necessary_for_escape (C : SplitCover) (F : SexticFiniteness) (E : EllipticCosetPairing)
    (B : OrdinateCosetPairing) (G : StarCosetPairing) (RF : FibreFinite) (SF : ShiftFiniteness)
    {T D : Set ℚ} (ft : T.Finite) (tp : ∀ t∈T, 0<t) (fd : D.Finite) (dp : ∀ d∈D, 0<d) :
    ∃ U : Set (Grid ℤ), U.Finite ∧ ∀ g∈candidates, g∉U →
      ∀ f : Flags, marked T g f → 4≤count f →
        ¬OffTies g ∧ ¬InMenu D (scoreInvariant g) ∧ count f=4 := by
  refine ⟨_,finite_four C F E B G RF SF ft tp fd dp,?_⟩
  intro g hg out f m n
  have excluded : ¬(OffTies g ∨ InMenu D (scoreInvariant g) ∨ 5≤count f) :=
    fun h => out ⟨hg,f,m,n,h⟩
  exact ⟨fun h => excluded (Or.inl h),fun h => excluded (Or.inr (Or.inl h)),
    by have h : ¬5≤count f := fun h => excluded (Or.inr (Or.inr h)); omega⟩

#print axioms finite_four
#print axioms necessary_for_escape
end OMA.SemiMagicCubes.WholeSquareFourMixedInvariant
