import WitnessPairClosure

namespace OMA.WitnessPairClosure

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r120_counts : totals (block r12 0) = (222,176,0) := by
  decide +kernel

end OMA.WitnessPairClosure

#print axioms OMA.WitnessPairClosure.r120_counts
