import WitnessTaxicabGraphTable0
import WitnessTaxicabGraphTable1
import WitnessTaxicabGraphTable2
import WitnessTaxicabGraphTable3
import WitnessTaxicabGraphTable4
import WitnessTaxicabGraphTable5
import WitnessTaxicabGraphTable6
import WitnessTaxicabGraphTable7

namespace OMA.WitnessTaxicabGraph

def table : List (List Entry) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table_shape : shape table=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table_size : table.length=32 ∧ table.flatten.length=1776 := by
  decide +kernel

theorem table_origins : table.flatten.all Entry.checked=true := by
  simp only [table,List.flatten_append,List.all_append,part0_origins,part1_origins,part2_origins,part3_origins,part4_origins,part5_origins,part6_origins,part7_origins,Bool.and_self]

end OMA.WitnessTaxicabGraph

#print axioms OMA.WitnessTaxicabGraph.table_shape
#print axioms OMA.WitnessTaxicabGraph.table_size
#print axioms OMA.WitnessTaxicabGraph.table_origins
