import WitnessCrossDiagonalScope

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh1_checked : metrics (block freshControl 1) = (32,4,2,0) ∧
    (block freshControl 1).all crossOK = true := by
  decide +kernel

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.fresh1_checked
