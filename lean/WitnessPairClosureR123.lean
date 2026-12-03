import WitnessPairClosure

namespace OMA.WitnessPairClosure

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r123_counts : totals (block r12 3) = (222,192,0) := by
  decide +kernel

end OMA.WitnessPairClosure

#print axioms OMA.WitnessPairClosure.r123_counts
