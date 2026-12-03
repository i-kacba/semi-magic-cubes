import WitnessCrossDiagonalScope

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh3_checked : metrics (block freshControl 3) = (32,16,16,0) ∧
    (block freshControl 3).all crossOK = true := by
  decide +kernel

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.fresh3_checked
