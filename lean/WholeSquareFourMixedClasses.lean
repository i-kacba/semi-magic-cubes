import WholeSquareFiveMixedClasses
import WholeSquareThreeConnectedClasses
import WholeSquareMixedCubicStarsCover

/-! Any four scattered mixed cubic classes away from the two transversal ties. -/
namespace OMA.SemiMagicCubes.WholeSquareFourMixedClasses

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (mixed SplitCover SexticFiniteness)
open WholeSquareMixedCubicMarks (I Flags count reach)
open WholeSquareMixedCubicGrid (marked)
open WholeSquareMixedCubicBlock (EllipticCosetPairing)
open WholeSquareMixedCubicBlockFour (OrdinateCosetPairing)
open WholeSquareThreeConnectedClasses (finite_connected)
open WholeSquareMixedCubicStars (OffTies StarCosetPairing MarkedArms Arm Perm
  four_marks mark mark_in_stars finite_stars)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

private theorem mixed_eq (g : Grid ℤ) (i j : I) :
    WholeSquareMixedCubicBlockRatios.mixed g (i,j)=mixed g i j := by
  fin_cases i <;> fin_cases j <;> exact mul_comm _ _

private theorem wpos {g : Grid ℤ} (hg : g ∈ candidates) {T : Set ℚ}
    (positive : ∀ t ∈ T, 0<t) (i j : I) {d u : ℚ} (dT : d ∈ T)
    (hu : mixed g i j=d*u^3) : 0<u := by
  have h : 0<d*u^3 := hu ▸ WholeSquareMixedCubicBand.mixed_pos hg i j
  have p := pos_of_mul_pos_right h (positive d dT).le
  exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using p)

/-- At least four marked positions from a common finite class menu suffice
away from the two same-parity transversal ties. No class of the six-gap
product enters the hypothesis. -/
theorem finite_four_off_ties (C : SplitCover) (F : SexticFiniteness)
    (E : EllipticCosetPairing) (B : OrdinateCosetPairing) (G : StarCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) {T : Set ℚ}
    (ft : T.Finite) (positive : ∀ t ∈ T, 0<t) :
    {g ∈ candidates | OffTies g ∧ ∃ f : Flags, marked T g f ∧ 4≤count f}.Finite := by
  have fConnected := finite_connected C F B RF SF ft positive
  have fStars := finite_stars G RF SF ft positive
  have fMany := WholeSquareFiveMixedClasses.finite_five C F E RF SF ft positive
  apply (fConnected.union (fStars.union fMany)).subset
  rintro g ⟨hg,off,f,m,count4⟩
  by_cases count5 : 5 ≤ count f
  · exact Or.inr (Or.inr ⟨hg,f,m,count5⟩)
  rcases four_marks f (by omega) with band|⟨i,j,pat⟩|⟨i,j,pat⟩|⟨_,i,j,pat⟩
  · exact Or.inl ⟨hg,f,m,Or.inl band⟩
  · refine Or.inl ⟨hg,f,m,Or.inr ⟨i,j,?_⟩⟩
    intro k hk l hl
    simp [reach,(pat k l).mpr ⟨hk,hl⟩]
  · right; left
    let ρ : Perm := Equiv.swap 0 i
    let κ : Perm := Equiv.swap 0 j
    have iρ : ρ 0=i := Equiv.swap_apply_left 0 i
    have jκ : κ 0=j := Equiv.swap_apply_left 0 j
    have hits (k : Arm) : ∃ d ∈ T, ∃ u : ℚ, u≠0 ∧ mixed g (mark ρ κ k).1 (mark ρ κ k).2=d*u^3 := by
      apply m _ _
      apply (pat _ _).mpr
      simpa only [iρ,jκ] using mark_in_stars ρ κ k
    choose d dT u un hu using hits
    refine ⟨hg,ρ,κ,d,dT,?_,Or.inl off⟩
    intro k
    exact ⟨u k,wpos hg positive _ _ (dT k) (hu k),(mixed_eq g _ _).trans (hu k)⟩
  · exact Or.inl ⟨hg,f,m,Or.inr ⟨i,j,fun k hk l hl =>
      (pat k l).mpr ⟨fun e => (hk e).elim,fun e => (hl e).elim⟩⟩⟩

#print axioms finite_four_off_ties

end OMA.SemiMagicCubes.WholeSquareFourMixedClasses
