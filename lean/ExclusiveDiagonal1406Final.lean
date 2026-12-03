import ExclusiveDiagonal1406RowDual
import ExclusiveDiagonal1406DualClass
import ExclusiveDiagonal3926TranslationFive

/-! # The class `(37,1,38)`, unconditionally, and the four remaining twists

* `weak3`: `E₆(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₆(ℚ)` on `y² = x³ + 16·1406²`. It combines the rational side
  (`ExclusiveDiagonal1406DescentLocal.rationalSide`) with the dual classes
  (`ExclusiveDiagonal1406DualClass.dual_classes`).
* `finiteIndex1406`: rank at most two, by height descent.
* `row_not_37_1_38`: no scale-133 row (`H = 152551`, `K = 8727992`) has exclusive decomposition
  `(37,1,38)`.
* `row_four`: with `ExclusiveDiagonal3926TranslationFive.row_five`, every such row has one of
  `(1,7,8)`, `(31,151,182)`, `(4921,1,8)`, `(1147,64477,65624)`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Final

open RowLabelDenominators

theorem weak3 : ExclusiveDiagonal1406Height.Weak3_1406 :=
  ExclusiveDiagonal1406RowDual.weak3_of_dual ExclusiveDiagonal1406DualClass.dual_classes

theorem finiteIndex1406 : ExclusiveDiagonal1406Curve.FiniteIndex1406 :=
  ExclusiveDiagonal1406Height.finiteIndex_of_weak3 weak3

/-- **No scale-133 row has exclusive decomposition `(37,1,38)`.** -/
theorem row_not_37_1_38 (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (37, 1, 38) :=
  ExclusiveDiagonal1406RowDual.row_not_37_1_38_of_dual ExclusiveDiagonal1406DualClass.dual_classes
    r hH hK

def four : List (ℕ × ℕ × ℕ) := [(1,7,8), (31,151,182), (4921,1,8), (1147,64477,65624)]

/-- **Every scale-133 row has one of four exclusive decompositions.** -/
theorem row_four (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ four := by
  have hs := ExclusiveDiagonal3926TranslationFive.row_five r hH hK
  have hn := row_not_37_1_38 r hH hK
  simpa only [ExclusiveDiagonal3926TranslationFive.five, four, List.mem_cons, List.not_mem_nil,
    hn, false_or] using hs

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Final

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Final.weak3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Final.finiteIndex1406
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Final.row_not_37_1_38
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Final.row_four
