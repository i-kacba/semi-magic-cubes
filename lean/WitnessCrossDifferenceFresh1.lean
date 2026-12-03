import WitnessCrossDifferenceScope

namespace OMA.WitnessCrossDifference

open OMA.WitnessVaryingTrades
open OMA.WitnessCrossSections (setup)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh1_checked : Certificate (setup freshControl 1) [24,50,16,9] := by
  decide +kernel

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.fresh1_checked
