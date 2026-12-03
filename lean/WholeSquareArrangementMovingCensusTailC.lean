import WholeSquareArrangementMovingCensusTail

/-! Kernel replay of part of the seven-mixed-cell table join. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem tail_14 : (tailSeedsFor 14).all (tailReject tailSteps) := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem tail_6 : (tailSeedsFor 6).all (tailReject tailSteps) := by cbv

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
