import RectangleGapRatio
import SuppliedSecondDescent
import SuppliedFirstDescent
import RectangleProperSubsets

/-! The quotient obstructions from the two supplied tables apply at every
rectangle of any ordered rational cube grid: perpendicular gap ratios `19/5`,
`1/45` and their reciprocals are impossible. The rectangles `0, 1, 45, 46` and
`3, 63, 231, 291` are minimal non-realizable offset sets. -/

namespace OMA.SemiMagicCubes.SuppliedGapRatios

open ResearchClaims

theorem excluded_19_5 {x : Grid ℚ} (hx : SortedRootGrid x) {i k j l : Fin 3}
    (hik : i < k) (hjl : j < l) :
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ 19/5 ∧
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ 5/19 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) SuppliedSecondDescent.not_positivePoint
    hx hik hjl

/-- From the first supplied table: `E(1, 45) : Y² = X³ + (135X + 180)²` has only its
3-torsion (`SuppliedFirstDescent.no_positivePoint`), so neither `1/45` nor `45/1` occurs. -/
theorem excluded_1_45 {x : Grid ℚ} (hx : SortedRootGrid x) {i k j l : Fin 3}
    (hik : i < k) (hjl : j < l) :
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ 1/45 ∧
    (x i l^3-x i j^3)/(x k j^3-x i j^3) ≠ 45/1 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) SuppliedFirstDescent.no_positivePoint
    hx hik hjl

open RectangleProperSubsets ShapeTranslate in
/-- The rectangle `0, 1, 45, 46` of the first table is a minimal non-realizable offset set:
it is not realizable, but every proper subset is. -/
theorem minimal_0_1_45 :
    ¬ Realizable (corners 0 1 45) ∧ ∀ s ⊂ corners 0 1 45, Realizable s := by
  simpa using minimal (o := 0) (m := 1) (n := 45) (L := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl SuppliedFirstDescent.no_positivePoint)

open RectangleProperSubsets ShapeTranslate in
/-- The rectangle `3, 63, 231, 291` of the second table is a minimal non-realizable offset set. -/
theorem minimal_3_60_228 :
    ¬ Realizable (corners 3 60 228) ∧ ∀ s ⊂ corners 3 60 228, Realizable s := by
  have h := minimal (o := 3) (m := 5) (n := 19) (L := 12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inr SuppliedSecondDescent.not_positivePoint)
  norm_num at h
  exact h

#print axioms SuppliedSecondDescent.second_not_realizable
#print axioms SuppliedFirstDescent.first_excluded
#print axioms excluded_19_5
#print axioms excluded_1_45
#print axioms minimal_0_1_45
#print axioms minimal_3_60_228

end OMA.SemiMagicCubes.SuppliedGapRatios
