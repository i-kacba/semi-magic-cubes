import WitnessCrossDifferenceScope

namespace OMA.WitnessCrossDifference

open OMA.WitnessVaryingTrades
open OMA.WitnessCrossSections (setup)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh3_checked : Certificate (setup freshControl 3) [24,50,16,15] := by
  decide +kernel

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.fresh3_checked
