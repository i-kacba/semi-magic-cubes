import WholeSquareArrangementMovingCensus

/-! Kernel replay on a subset of the smaller connected masks. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem run0 : outputCheck schedules[0] := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem run1 : outputCheck schedules[1] := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem run2 : outputCheck schedules[2] := by cbv

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
