import WitnessTaxicabGraphTable

namespace OMA.WitnessTaxicabGraph

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check430 : blockCheck table 4 3 [1,2,3,4] 65 60 480 := by
  decide +kernel

end OMA.WitnessTaxicabGraph

#print axioms OMA.WitnessTaxicabGraph.check430
