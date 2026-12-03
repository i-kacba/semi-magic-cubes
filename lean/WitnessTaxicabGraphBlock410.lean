import WitnessTaxicabGraphTable

namespace OMA.WitnessTaxicabGraph

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check410 : blockCheck table 4 1 [1,2,3,4] 65 60 480 := by
  decide +kernel

end OMA.WitnessTaxicabGraph

#print axioms OMA.WitnessTaxicabGraph.check410
