import ExclusiveDiagonalHeight
import ExclusiveDiagonalTranslation
import ExclusiveDiagonalReductionRow

/-! # `FiniteIndex` and the class `(7,1,8)`, unconditionally

* `finiteIndex`: every rational point of `E : y² = x³ + 784` has a positive multiple in
  `ℤG + ℕT`. From `weak3` (`E(ℚ) = ℤG + ℕT + 3E(ℚ)`, `ExclusiveDiagonalTranslation`) and the
  descent of the naive height (`ExclusiveDiagonalHeight.heightDescent`) through
  `finiteIndex_of_descent`.
* `row_not_781`: no scale-133 row has exclusive decomposition `(7,1,8)`. This is
  `ExclusiveDiagonalReductionRow.row_not_781_of_finiteIndex` with `finiteIndex`; the reduction
  maps are `ExclusiveDiagonalReduction`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalHeightRow

open RowLabelDenominators ExclusiveDiagonalMW ExclusiveDiagonalHeightDescent ExclusiveDiagonalHeight

/-- **Every rational point of `y² = x³ + 784` has a positive multiple in `ℤG + ℕT`.** -/
theorem finiteIndex : FiniteIndex :=
  finiteIndex_of_descent ExclusiveDiagonalTranslation.weak3 heightDescent

/-- **No scale-133 row has exclusive decomposition `(7,1,8)`.** -/
theorem row_not_781 (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (7, 1, 8) :=
  ExclusiveDiagonalReductionRow.row_not_781_of_finiteIndex finiteIndex r hH hK

end OMA.SemiMagicCubes.ExclusiveDiagonalHeightRow

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalHeightRow.finiteIndex
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalHeightRow.row_not_781
