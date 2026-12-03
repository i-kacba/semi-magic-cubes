import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard36 : scan 1153 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard37 : scan 1185 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard38 : scan 1217 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard39 : scan 1249 = ⟨33,[⟨1251,[⟨35,168⟩,⟨1251,1252⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard36
#print axioms OMA.WitnessGapJoin.shard37
#print axioms OMA.WitnessGapJoin.shard38
#print axioms OMA.WitnessGapJoin.shard39
