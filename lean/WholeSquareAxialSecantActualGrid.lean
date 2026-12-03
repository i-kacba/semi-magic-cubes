import WholeSquareAxialSecantCount
import WholeSquareAxialRelationGrid

/-! Counting actual signed relations on the six rational gap curves. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSecantActualGrid

open ResearchClaims WholeSquareAxialSecantCount WholeSquareAxialRelationGrid
open WholeSquareIntegralTwist (Models)
open WholeSquareBiaxialDescent (Axis axisGap)
open WholeSquareAxialSecantLattice (signed_relation_forms)

def SignedUnit {G : Type*} [AddCommGroup G] (p q r : G) : Prop :=
  ∃ a b c : ℤ, (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧ (c=1 ∨ c= -1) ∧
    a • p+b • q+c • r=0

theorem signedUnit_iff_forms {G : Type*} [AddCommGroup G] (p q r : G) :
    SignedUnit p q r ↔ p+q+r=0 ∨ p=q+r ∨ q=p+r ∨ r=p+q := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,e⟩
    exact signed_relation_forms ha hb hc e
  · rintro (e|e|e|e)
    · exact ⟨1,1,1,Or.inl rfl,Or.inl rfl,Or.inl rfl,by simpa using e⟩
    · refine ⟨-1,1,1,Or.inr rfl,Or.inl rfl,Or.inl rfl,?_⟩
      simp only [neg_zsmul,one_zsmul]
      rw [e]
      abel
    · refine ⟨1,-1,1,Or.inl rfl,Or.inr rfl,Or.inl rfl,?_⟩
      simp only [neg_zsmul,one_zsmul]
      rw [e]
      abel
    · refine ⟨1,1,-1,Or.inl rfl,Or.inl rfl,Or.inr rfl,?_⟩
      simp only [neg_zsmul,one_zsmul]
      rw [e]
      abel

def axisSigned {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis) : Prop :=
  SignedUnit (stripMark hg M s 0) (stripMark hg M s 1) (stripMark hg M s 2)

private theorem indexPair_lt (j : Fin 3) : (indexPair j).1 < (indexPair j).2 := by
  revert j
  decide

/-- The signed unit relation on either of the actual reduced gap models. -/
theorem axisSigned_iff {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis) :
    axisSigned hg M s ↔ s.elim (fun i => rowResiduals g i=0)
      (fun i => rowResiduals (fun a b => g b a) i=0) := by
  unfold axisSigned
  rw [signedUnit_iff_forms]
  cases s with
  | inl i =>
      have h := signed_on_grid hg (indexPair_lt i) (M.dp (.inl i)) (M.mp (.inl i))
        (show g (indexPair i).2 0 ^ 3-g (indexPair i).1 0 ^ 3 =
          (M.d (.inl i):ℤ)*(M.m (.inl i):ℤ)^3 from M.gap (.inl i))
      have row : rowResiduals g i = residual g (indexPair i).1 (indexPair i).2 := by
        fin_cases i <;> rfl
      rw [show (Sum.elim (fun i => rowResiduals g i=0)
        (fun i => rowResiduals (fun a b => g b a) i=0) (.inl i)) = (rowResiduals g i=0) by rfl, row]
      exact h
  | inr i =>
      have h := signed_on_grid (AxialSearch.transpose_grid hg) (indexPair_lt i)
        (M.dp (.inr i)) (M.mp (.inr i))
        (show g 0 (indexPair i).2 ^ 3-g 0 (indexPair i).1 ^ 3 =
          (M.d (.inr i):ℤ)*(M.m (.inr i):ℤ)^3 from M.gap (.inr i))
      have row : rowResiduals (fun a b => g b a) i =
        residual (fun a b => g b a) (indexPair i).1 (indexPair i).2 := by
        fin_cases i <;> rfl
      rw [show (Sum.elim (fun i => rowResiduals g i=0)
        (fun i => rowResiduals (fun a b => g b a) i=0) (.inr i)) =
          (rowResiduals (fun a b => g b a) i=0) by rfl, row]
      exact h

open scoped Classical

noncomputable def countActual {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) : ℕ :=
  (Finset.univ.filter (axisSigned hg M)).card

/-- At most two of the six actual rational marked triples admit a signed unit relation. -/
theorem at_most_two_actual {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) :
    countActual hg M ≤ 2 := by
  unfold countActual
  rw [Finset.filter_congr (fun s _ => axisSigned_iff hg M s)]
  have split :
      (Finset.univ.filter (fun s : Axis => s.elim (fun i => rowResiduals g i=0)
        (fun i => rowResiduals (fun a b => g b a) i=0))) =
      (Finset.univ.filter (fun i => rowResiduals g i=0)).disjSum
        (Finset.univ.filter (fun i => rowResiduals (fun a b => g b a) i=0)) := by
    ext s
    cases s <;> simp
  rw [split,Finset.card_disjSum]
  exact at_most_two hg

#print axioms axisSigned_iff
#print axioms at_most_two_actual

end OMA.SemiMagicCubes.WholeSquareAxialSecantActualGrid
