import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard28 : scan 897 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard29 : scan 929 = ⟨33,[⟨950,[⟨81,148⟩,⟨950,951⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard30 : scan 961 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard31 : scan 993 = ⟨32,[]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard28
#print axioms OMA.WitnessGapJoin.shard29
#print axioms OMA.WitnessGapJoin.shard30
#print axioms OMA.WitnessGapJoin.shard31
