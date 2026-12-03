import Mathlib

/-! Dimension, rank and finite-reading transfer for rank-three Heron offsets. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankThreeOffset

/-- The stratified lower lift bound is exact when the fibre through the
physical point has local dimension at most one. -/
theorem lift_dimension_exact {j image lift fibre : ℕ}
    (baseBound : image ≤ j) (fibreBound : fibre ≤ 1)
    (lower : j+1 ≤ lift) (dimension : lift ≤ image+fibre) :
    lift = j+1 ∧ image = j ∧ fibre = 1 := by omega

/-- A lift containing the whole minimal fibre direction in its span,
and dominating the base anomaly, has the full preimage span. -/
theorem lift_span_exact {a h upstairs kernel image : ℕ}
    (containsDirection : a ≤ kernel) (kernelBound : kernel ≤ a)
    (dominates : image = h) (dimension : upstairs = kernel+image) :
    upstairs = a+h := by omega

/-- The strongest subgroup index for an offset of rank t has anomaly
inequality h ≤ j+t-1. Known geometric exclusions impose
h+a ≥ j+4 on the exact lift of dimension j+1. -/
theorem first_offset_remainder {a t j h : ℕ}
    (direction : a = 2 ∨ a = 3) (rank : t ≤ 3)
    (base : 1 ≤ j ∧ j ≤ 2) (anomaly : h+1 ≤ j+t) (allowedLift : j+4 ≤ h+a) :
    (a = 2 ∧ t = 3 ∧ ((j = 1 ∧ h = 3) ∨ (j = 2 ∧ h = 4))) ∨
    (a = 3 ∧ t = 2 ∧ ((j = 1 ∧ h = 2) ∨ (j = 2 ∧ h = 3))) ∨
    (a = 3 ∧ t = 3 ∧ ((j = 1 ∧ (h = 2 ∨ h = 3)) ∨
                       (j = 2 ∧ (h = 3 ∨ h = 4)))) := by
  omega

/-- If the entire offset surface is ordinary in the span test and an
anomalous direction fibres it over a curve, that curve has span at least
two. A surviving terminal reading has rank equal to that span. -/
theorem moving_curve_span {h t b curveSpan curveRank : ℕ}
    (surfaceNotAnomalous : t+2 ≤ h) (extension : h ≤ b+curveSpan)
    (direction : b ≤ t) (terminalRank : curveRank = curveSpan)
    (rankBound : curveRank ≤ t) :
    t+2 ≤ b+curveSpan ∧ 2 ≤ curveSpan ∧ curveSpan ≤ t := by omega

/-- A positive-rank image of a curve in a torsion translate of its
full rank remains anomalous at its strongest subgroup index. -/
theorem full_span_obstruction {h t k i newSpan newRank : ℕ}
    (full : h = t) (inside : i = k) (span : newSpan+k = h)
    (rank : newRank+i = t) : newSpan = newRank := by omega

/-- On the surviving offset surfaces any ordinary nontorsion image must
be the rank-one curve from the span-four, rank-three, a=3 case. -/
theorem surface_escape {a t h k i newSpan newRank newDim : ℕ}
    (direction : a = 2 ∨ a = 3) (rankBound : t ≤ 3) (gap : h ≤ t+1)
    (inside : i ≤ k) (span : newSpan+k = h) (rank : newRank+i = t)
    (positive : 0 < newRank) (dimension : 0 < newDim)
    (ordinary : newDim+newRank ≤ newSpan)
    (curveLift : newDim = 1 → 5 ≤ a+k) :
    a = 3 ∧ t = 3 ∧ h = 4 ∧ k = 2 ∧ i = 2 ∧
      newDim = 1 ∧ newSpan = 2 ∧ newRank = 1 := by
  have one : newDim = 1 := by omega
  have lift := curveLift one
  omega

/-- Two complementary surface kernels cannot both lie in a rank-three
torsion span. The equality is the dimension formula for their sum. -/
theorem complementary_kernels_conflict {joined : ℕ}
    (dimension : joined+0 = 2+2) (inRankThree : joined ≤ 3) : False := by omega

/-- Northcott supplies the finite menu, and nontorsion field recovery plus
fixed-twist finiteness supplies the finite fibres. Each grid may use a
different reading from the menu. -/
theorem finite_from_reading_menu {Grid Reading : Type*}
    (grids : Set Grid) (menu : Finset Reading) (uses : Grid → Reading → Prop)
    (fibres : ∀ b ∈ menu, ({g | g ∈ grids ∧ uses g b} : Set Grid).Finite)
    (cover : ∀ g ∈ grids, ∃ b ∈ menu, uses g b) : grids.Finite := by
  apply (menu.finite_toSet.biUnion fun b hb => fibres b hb).subset
  intro g hg
  obtain ⟨b, hb, h⟩ := cover g hg
  exact Set.mem_iUnion₂_of_mem hb ⟨hg, h⟩

#print axioms lift_dimension_exact
#print axioms lift_span_exact
#print axioms first_offset_remainder
#print axioms moving_curve_span
#print axioms full_span_obstruction
#print axioms surface_escape
#print axioms complementary_kernels_conflict
#print axioms finite_from_reading_menu

end OMA.SemiMagicCubes.WholeSquareHeronRankThreeOffset
