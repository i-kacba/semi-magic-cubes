import WholeSquareArrangementMovingCensusCorner

/-! Kernel replay of one part of the mixed corner join. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem corner_12 : (cornerSeedsFor 12).all eliminatesCorner := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem corner_7 : (cornerSeedsFor 7).all eliminatesCorner := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem corner_14 : (cornerSeedsFor 14).all eliminatesCorner := by cbv

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
