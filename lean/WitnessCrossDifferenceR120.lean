import WitnessCrossDifferenceScope

namespace OMA.WitnessCrossDifference

open OMA.WitnessVaryingTrades
open OMA.WitnessCrossSections (setup)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r120_checked : Certificate (setup r12Control 0) [24,50,17,16] := by
  decide +kernel

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.r120_checked
