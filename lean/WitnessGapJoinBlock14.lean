import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard56 : scan 1793 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard57 : scan 1825 = ⟨33,[⟨1851,[⟨507,520⟩,⟨1851,1852⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard58 : scan 1857 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard59 : scan 1889 = ⟨33,[⟨1919,[⟨722,729⟩,⟨1919,1920⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard56
#print axioms OMA.WitnessGapJoin.shard57
#print axioms OMA.WitnessGapJoin.shard58
#print axioms OMA.WitnessGapJoin.shard59
