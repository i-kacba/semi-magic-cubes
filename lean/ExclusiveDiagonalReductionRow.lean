import ExclusiveDiagonalReduction
import ExclusiveDiagonalTorsionRow
import ExclusiveDiagonalWeakTwoRow

/-! # The class `(7,1,8)` for actual rows, with the reduction maps proved

`ExclusiveDiagonalReduction` proves `ReductionHom ℓ` for every prime `ℓ ∉ {2, 3, 7}`. So the
row exclusions of the class `(7,1,8)` keep only their global premise:

* `row_not_781_of_weak2`: the 2-Selmer statement `Weak2` (`E(ℚ) = ℤG + 2E(ℚ)`);
* `row_not_781_of_finiteIndex`: rank at most one, `FiniteIndex`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalReductionRow

open RowLabelDenominators ExclusiveDiagonalMW ExclusiveDiagonalKummer ExclusiveDiagonalReduction

/-- **No scale-133 row has exclusive decomposition `(7,1,8)`, given `Weak2`.** -/
theorem row_not_781_of_weak2 (hW2 : Weak2) (r : Row) (hH : r.H = 152551)
    (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (7, 1, 8) :=
  ExclusiveDiagonalWeakTwoRow.row_not_781_of_weak2 hW2 red11 red17 red23 red71 r hH hK

/-- **No scale-133 row has exclusive decomposition `(7,1,8)`, given `FiniteIndex`.** -/
theorem row_not_781_of_finiteIndex (hFI : FiniteIndex) (r : Row) (hH : r.H = 152551)
    (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ≠ (7, 1, 8) :=
  ExclusiveDiagonalTorsionRow.row_not_781 hFI red5 red11 red13 red17 red23 red71 r hH hK

end OMA.SemiMagicCubes.ExclusiveDiagonalReductionRow

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalReductionRow.row_not_781_of_weak2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalReductionRow.row_not_781_of_finiteIndex
