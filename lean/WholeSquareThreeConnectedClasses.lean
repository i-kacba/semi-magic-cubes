import WholeSquareMixedCubicGrid
import WholeSquareMixedCubicBlockFour

/-! A connected triple of edges in the table of omitted indices is a
band or three corners. No restriction on the total gap product is used. -/
namespace OMA.SemiMagicCubes.WholeSquareThreeConnectedClasses

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicMarks (I Flags count reach band menu menu_finite reach_represents)
open WholeSquareMixedCubicBand (lo hi mixed verticalGap horizontalGap SplitCover SexticFiniteness)
open WholeSquareMixedCubicGrid (marked)
open WholeSquareMixedCubicBlockFour (OrdinateCosetPairing finite_four_mixed_classes)
open WholeSquareMixedCubicBlockFourRatios (Four card)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)

def hasBlock (f : Flags) : Prop :=
  ∃ i j : I, ∀ k : I, k≠i → ∀ l : I, l≠j → f k l=true

def elbow (f : Flags) : Prop :=
  ∃ i k j l : I, k≠i ∧ l≠j ∧ f i j=true ∧ f k j=true ∧ f i l=true

private theorem card_outside : ∀ i j (p : Four), (card i j p).1≠i ∧ (card i j p).2≠j := by decide

private theorem mixed_eq (g : Grid ℤ) (i j : I) :
    WholeSquareMixedCubicBlockRatios.mixed g (i,j)=mixed g i j := by
  fin_cases i <;> fin_cases j <;> exact mul_comm _ _

theorem finite_connected (C : SplitCover) (F : SexticFiniteness) (E : OrdinateCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) {T : Set ℚ} (ft : T.Finite) (tp : ∀ t∈T, 0<t) :
    {g ∈ candidates | ∃ f : Flags, marked T g f ∧ (band (reach f) ∨ hasBlock (reach f))}.Finite := by
  let S := menu T
  have fs : S.Finite := menu_finite ft
  have sp : ∀ s∈S, 0<s := by
    rintro s (old|⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,rfl⟩)
    · exact tp _ old
    · exact div_pos (mul_pos (tp _ ha) (tp _ hc)) (tp _ hb)
  apply ((WholeSquareMixedCubicBand.finite_bands C F RF SF fs sp).union
    (finite_four_mixed_classes E RF SF fs sp)).subset
  rintro g ⟨hg,f,m,placement⟩
  have ord : ∀ i : I, lo i < hi i := by decide
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have vp (i : I) : 0<verticalGap g i :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.2.1 0 (ord i)))
  have hp (j : I) : 0<horizontalGap g j :=
    sub_pos.mpr (mono (by exact_mod_cast hg.1.2.2.1 0 (ord j)))
  have rep : marked S g (reach f) := reach_represents vp hp m
  rcases placement with (⟨i,r⟩|⟨j,c⟩)|⟨i,j,h⟩
  · exact Or.inl ⟨hg,Or.inl ⟨i,fun j => rep i j (r j)⟩⟩
  · exact Or.inl ⟨hg,Or.inr ⟨j,fun i => rep i j (c i)⟩⟩
  · have hits (p : Four) := rep _ _ (h _ (card_outside i j p).1 _ (card_outside i j p).2)
    choose d hd z zn eq using hits
    refine Or.inr ⟨hg,i,j,d,hd,fun p => ⟨z p,?_,?_⟩⟩
    · have hpos : 0<d p*(z p)^3 := eq p ▸ WholeSquareMixedCubicBand.mixed_pos hg _ _
      have pz := pos_of_mul_pos_right hpos (sp _ (hd p)).le
      exact mono.lt_iff_lt.mp (by simpa using pz)
    · exact (mixed_eq g _ _).trans (eq p)

private abbrev Triple := Bool × Bool × Bool
private def row (t : Triple) : I → Bool := ![t.1,t.2.1,t.2.2]
private def table (a b c : Triple) : Flags := ![row a,row b,row c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tables : ∀ a b c : Triple, let f := table a b c
    (band f ∨ elbow f) ↔ (band (reach f) ∨ hasBlock (reach f)) := by
  unfold band elbow hasBlock
  decide +kernel

/-- This characterizes the band/block completion even for larger mark sets. -/
theorem connected_iff (f : Flags) :
    (band f ∨ elbow f) ↔ (band (reach f) ∨ hasBlock (reach f)) := by
  let t (i : I) : Triple := (f i 0,f i 1,f i 2)
  have e : table (t 0) (t 1) (t 2)=f := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [e] using tables (t 0) (t 1) (t 2)

theorem finite_band_or_elbow (C : SplitCover) (F : SexticFiniteness) (E : OrdinateCosetPairing)
    (RF : FibreFinite) (SF : ShiftFiniteness) {T : Set ℚ} (ft : T.Finite) (tp : ∀ t∈T, 0<t) :
    {g ∈ candidates | ∃ f : Flags, marked T g f ∧ (band f ∨ elbow f)}.Finite := by
  apply (finite_connected C F E RF SF ft tp).subset
  rintro g ⟨hg,f,m,h⟩
  exact ⟨hg,f,m,(connected_iff f).mp h⟩

#print axioms finite_connected
#print axioms connected_iff
#print axioms finite_band_or_elbow
end OMA.SemiMagicCubes.WholeSquareThreeConnectedClasses
