import WholeSquareArrangementMovingCensusCorner

/-! Kernel replay of one part of the mixed corner join. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
theorem corner_6 : (cornerSeedsFor 6).all eliminatesCorner := by cbv

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
