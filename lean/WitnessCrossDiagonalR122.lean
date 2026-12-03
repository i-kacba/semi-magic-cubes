import WitnessCrossDiagonalScope

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r122_checked : metrics (block r12Control 2) = (32,8,0,0) ∧
    (block r12Control 2).all crossOK = true := by
  decide +kernel

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.r122_checked
