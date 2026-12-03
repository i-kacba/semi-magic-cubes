import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard52 : scan 1665 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard53 : scan 1697 = ⟨33,[⟨1705,[⟨25,206⟩,⟨1705,1706⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard54 : scan 1729 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard55 : scan 1761 = ⟨35,[⟨1766,[⟨120,223⟩,⟨1766,1767⟩]⟩,⟨1772,[⟨62,213⟩,⟨1772,1773⟩]⟩,⟨1773,[⟨170,243⟩,⟨1773,1774⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard52
#print axioms OMA.WitnessGapJoin.shard53
#print axioms OMA.WitnessGapJoin.shard54
#print axioms OMA.WitnessGapJoin.shard55
