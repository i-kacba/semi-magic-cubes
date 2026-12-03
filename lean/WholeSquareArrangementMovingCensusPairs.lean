import WholeSquareArrangementMovingCensus

/-! Split the largest mask by its first mixed pair. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

def branchPair5 (a b : ℕ) : Output :=
  let s := schedules[5]
  extend (guardLists s.mask) 3 (setState blankState 1 (.mixed a)) (.mixed b) (fun q =>
    if promising records s.pureSteps 3 q then
      fillMixed records (guardLists s.mask) s.mask s.pureSteps [2,6,5,7] q
    else [])

theorem branch5_pairs (a : ℕ) :
    branch5 a = mixedLabels.flatMap (branchPair5 a) := rfl

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
