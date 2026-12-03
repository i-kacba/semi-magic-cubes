import WitnessCrossDiagonalScope

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1933_checked : metrics (block p193Control 3) = (32,8,8,0) ∧
    (block p193Control 3).all crossOK = true := by
  decide +kernel

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.p1933_checked
