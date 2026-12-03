import WholeSquareArrangementMovingCensusCorner

/-! Kernel replay of one part of the mixed corner join. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem corner_2 : (cornerSeedsFor 2).all eliminatesCorner := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem corner_3 : (cornerSeedsFor 3).all eliminatesCorner := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem corner_4 : (cornerSeedsFor 4).all eliminatesCorner := by cbv

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
