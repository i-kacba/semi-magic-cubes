import WitnessCrossDifferenceScope

namespace OMA.WitnessCrossDifference

open OMA.WitnessVaryingTrades
open OMA.WitnessCrossSections (setup)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1933_checked : Certificate (setup p193Control 3) [18,28,9,8] := by
  decide +kernel

end OMA.WitnessCrossDifference

#print axioms OMA.WitnessCrossDifference.p1933_checked
