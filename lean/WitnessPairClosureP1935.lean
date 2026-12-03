import WitnessPairClosure

namespace OMA.WitnessPairClosure

open OMA.WitnessVaryingTrades

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem p1935_counts : totals (block p193 5) = (252,230,0) := by
  decide +kernel

end OMA.WitnessPairClosure

#print axioms OMA.WitnessPairClosure.p1935_counts
