import WitnessCrossDiagonalScope

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r123_checked : metrics (block r12Control 3) = (32,8,8,0) ∧
    (block r12Control 3).all crossOK = true := by
  decide +kernel

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.r123_checked
