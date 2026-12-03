import ExclusiveDiagonalSix
import ExclusiveDiagonal3926TranslationWeak

/-! # Five remaining scale-133 twists

`ExclusiveDiagonalSix.row_six` restricts every primitive row with `H = 152551` and `K = 8727992`
to six coefficient triples. `ExclusiveDiagonal3926TranslationWeak.row_not_1_151_26` excludes
`(1,151,26)` with no hypothesis. Five triples remain. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationFive

open RowLabelDenominators

def five : List (ℕ × ℕ × ℕ) :=
  [(1,7,8), (31,151,182), (37,1,38), (4921,1,8), (1147,64477,65624)]

/-- **Every scale-133 row has one of five exclusive decompositions.** -/
theorem row_five (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ five := by
  have hs := ExclusiveDiagonalSix.row_six r hH hK
  have hn := ExclusiveDiagonal3926TranslationWeak.row_not_1_151_26 r hH hK
  simpa only [ExclusiveDiagonalSix.six, five, List.mem_cons, List.not_mem_nil, hn,
    false_or] using hs

end OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationFive

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926TranslationFive.row_five
