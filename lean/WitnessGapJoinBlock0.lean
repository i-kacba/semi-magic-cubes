import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard0 : scan 1 = ⟨33,[⟨15,[⟨2,9⟩,⟨15,16⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard1 : scan 33 = ⟨37,[⟨33,[⟨2,15⟩,⟨9,16⟩,⟨33,34⟩]⟩,⟨54,[⟨17,24⟩,⟨54,55⟩]⟩,⟨57,[⟨9,22⟩,⟨57,58⟩]⟩,⟨59,[⟨3,22⟩,⟨59,60⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard2 : scan 65 = ⟨34,[⟨92,[⟨11,30⟩,⟨92,93⟩]⟩,⟨96,[⟨20,33⟩,⟨96,97⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard3 : scan 97 = ⟨33,[⟨120,[⟨42,49⟩,⟨120,121⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard0
#print axioms OMA.WitnessGapJoin.shard1
#print axioms OMA.WitnessGapJoin.shard2
#print axioms OMA.WitnessGapJoin.shard3
