import WitnessTaxicabGraphTable

namespace OMA.WitnessTaxicabGraph

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check311 : blockCheck table 3 1 [5,6,7,8] 62 62 496 := by
  decide +kernel

end OMA.WitnessTaxicabGraph

#print axioms OMA.WitnessTaxicabGraph.check311
