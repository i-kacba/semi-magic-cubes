import WitnessCrossSectionsScope

namespace OMA.WitnessCrossSections

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem fresh0_checked : Certificate (setup freshControl 0) 10 := by
  decide +kernel

end OMA.WitnessCrossSections

#print axioms OMA.WitnessCrossSections.fresh0_checked
