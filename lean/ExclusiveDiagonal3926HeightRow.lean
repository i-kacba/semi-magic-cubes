import ExclusiveDiagonal3926Height
import ExclusiveDiagonal3926Row

/-! # The class `(1,151,26)` from weak 3-generation

`row_not_1_151_26_of_weak3`: given `Weak3_3926` (`E₃(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₃(ℚ)` on
`y² = x³ + 246615616`), no scale-133 row has exclusive decomposition `(1,151,26)`. This is
`ExclusiveDiagonal3926Row.row_not_1_151_26` with `FiniteIndex3926` from
`ExclusiveDiagonal3926Height.finiteIndex_of_weak3` (height descent). -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightRow

open RowLabelDenominators ExclusiveDiagonal3926Sieve ExclusiveDiagonal3926Height

/-- **No scale-133 row has exclusive decomposition `(1,151,26)`, given `Weak3_3926`.** -/
theorem row_not_1_151_26_of_weak3 (hW : Weak3_3926) (r : Row) (hH : r.H = 152551)
    (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (1, 151, 26) :=
  ExclusiveDiagonal3926Row.row_not_1_151_26 (finiteIndex_of_weak3 hW) r hH hK

end OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightRow

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightRow.row_not_1_151_26_of_weak3
