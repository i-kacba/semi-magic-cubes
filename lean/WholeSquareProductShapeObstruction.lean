import WholeSquareProductShape97
import WholeSquareProductShapeGrid

/-! A scale-independent obstruction on one shape, and its precise quantifier scope. -/
namespace OMA.SemiMagicCubes.WholeSquareProductShape
open ResearchClaims
/-- Equality of projective shapes is exactly reciprocal scaling of the two axes. -/
theorem same_shape_iff {a u b c a' u' b' c' : ℚ} (hu : u≠0) (ht : u'≠0) :
    (a/u=a'/u' ∧ u*b=u'*b' ∧ u*c=u'*c') ↔
      ∃ s : ℚ, s≠0 ∧ a'=s*a ∧ u'=s*u ∧ b'=b/s ∧ c'=c/s := by
  constructor
  · rintro ⟨A,B,C⟩
    have e := (div_eq_div_iff hu ht).mp A
    refine ⟨u'/u,div_ne_zero ht hu,?_,(div_mul_cancel₀ _ hu).symm,?_,?_⟩
    · field_simp [hu]
      linear_combination -e
    · rw [div_div_eq_mul_div,eq_div_iff ht]
      linear_combination -B
    · rw [div_div_eq_mul_div,eq_div_iff ht]
      linear_combination -C
  · rintro ⟨s,hs,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b,c⟩ := axis_rescaling a u b c s hs
    exact ⟨a.symm,b.symm,c.symm⟩

#print axioms same_shape_iff
namespace Example97

theorem positive_range : InRange v w (1000001/1000000) := by
  norm_num [InRange,v,w,lt_min_iff]

/-- Every possible choice of the rational boundary scale is ruled out for this shape. -/
theorem no_grid : ¬ ∃ (r : Grid ℚ) (h : ℚ), SortedRootGrid r ∧ Coordinates r k v w h := by
  rintro ⟨r,h,sorted,coords⟩
  obtain ⟨_,_,range,bd⟩ := grid_conditions sorted coords
  exact no_lift h (by have := range.1; linarith) bd

/-- The four interior cube tests on a positive ordered shape need not lift to a grid,
even when the open interval of admissible scales contains a rational. -/
theorem interior_insufficient : ¬ ∀ k' v' w' : ℚ, Ordered k' v' w' → Interior k' v' w' →
    (∃ h : ℚ, InRange v' w' h) →
    ∃ (r : Grid ℚ) (h : ℚ), SortedRootGrid r ∧ Coordinates r k' v' w' h := by
  intro all
  exact no_grid (all k v w ordered interior ⟨_,positive_range⟩)

#print axioms positive_range
#print axioms no_grid
#print axioms interior_insufficient
end Example97
end OMA.SemiMagicCubes.WholeSquareProductShape
