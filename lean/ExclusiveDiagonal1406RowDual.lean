import ExclusiveDiagonal1406Row
import ExclusiveDiagonal1406DescentLocal

/-! # The class `(37,1,38)` from the dual half of the descent alone

With the rational side proved (`ExclusiveDiagonal1406DescentLocal.rationalSide`), the exclusion of
`(37,1,38)` needs only `DualClasses1406`: every primitive point of `H : a³ − b³ = 11248w³` with
`w ≠ 0` has dual class `η²·1406²`, `4(−7229 + 7357η)` or `4(7357 − 7229η)`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406RowDual

open RowLabelDenominators

/-- `Weak3_1406` from the dual classes alone. -/
theorem weak3_of_dual (hD : ExclusiveDiagonal1406TranslationWeak.DualClasses1406) :
    ExclusiveDiagonal1406Height.Weak3_1406 :=
  ExclusiveDiagonal1406TranslationWeak.weak3_of_descent
    ExclusiveDiagonal1406DescentLocal.rationalSide hD

/-- **No scale-133 row has exclusive decomposition `(37,1,38)`, given `DualClasses1406`.** -/
theorem row_not_37_1_38_of_dual (hD : ExclusiveDiagonal1406TranslationWeak.DualClasses1406)
    (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (37, 1, 38) :=
  ExclusiveDiagonal1406Row.row_not_37_1_38_of_descent
    ExclusiveDiagonal1406DescentLocal.rationalSide hD r hH hK

end OMA.SemiMagicCubes.ExclusiveDiagonal1406RowDual

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406RowDual.weak3_of_dual
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406RowDual.row_not_37_1_38_of_dual
