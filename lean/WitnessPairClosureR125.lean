import WitnessPairClosure

namespace OMA.WitnessPairClosure

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r125_counts : totals (block r12 5) = (294,265,0) := by
  decide +kernel

end OMA.WitnessPairClosure

#print axioms OMA.WitnessPairClosure.r125_counts
