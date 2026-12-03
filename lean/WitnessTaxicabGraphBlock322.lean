import WitnessTaxicabGraphTable

namespace OMA.WitnessTaxicabGraph

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check322 : blockCheck table 3 2 [9,10,11,12] 56 56 448 := by
  decide +kernel

end OMA.WitnessTaxicabGraph

#print axioms OMA.WitnessTaxicabGraph.check322
