import WitnessCrossSectionsScope

namespace OMA.WitnessCrossSections

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r120_checked : Certificate (setup r12Control 0) 8 := by
  decide +kernel

end OMA.WitnessCrossSections

#print axioms OMA.WitnessCrossSections.r120_checked
