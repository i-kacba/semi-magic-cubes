import WholeSquareArrangementMovingCensusLeft
import WholeSquareArrangementMovingCensusLeftThree
import WholeSquareArrangementMovingCensusLeftTwelve
import WholeSquareArrangementMovingCensusOthers
import WholeSquareArrangementMovingCensusRight
import WholeSquareArrangementMovingCensusLast

/-! The exact two outputs of the six-mixed-cell mask. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

theorem profiles_238 : run records schedules[5] = [firstProfile,secondProfile] := by
  rw [run5_branches]
  simp [mixedLabels,branch_2,branch_3,branch_4,branch_12,branch_7,branch_14,branch_6]

theorem run5 : outputCheck schedules[5] := by
  have mask : schedules[5].mask = 238 := rfl
  simp [outputCheck, profiles_238, mask, outputFor]

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
#print axioms profiles_238
