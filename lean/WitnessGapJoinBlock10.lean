import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard40 : scan 1281 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard41 : scan 1313 = ⟨33,[⟨1327,[⟨295,314⟩,⟨1327,1328⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard42 : scan 1345 = ⟨34,[⟨1346,[⟨141,202⟩,⟨1346,1347⟩]⟩,⟨1359,[⟨8,177⟩,⟨1359,1360⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard43 : scan 1377 = ⟨33,[⟨1408,[⟨127,200⟩,⟨1408,1409⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard40
#print axioms OMA.WitnessGapJoin.shard41
#print axioms OMA.WitnessGapJoin.shard42
#print axioms OMA.WitnessGapJoin.shard43
