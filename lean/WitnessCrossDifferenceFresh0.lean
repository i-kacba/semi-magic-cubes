import WitnessCrossDifferenceScope

namespace OMA.WitnessCrossDifference

open OMA.WitnessVaryingTrades
open OMA.WitnessCrossSections (setup)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh0_checked : Certificate (setup freshControl 0) [24,50,16,15] := by
  decide +kernel

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.fresh0_checked
