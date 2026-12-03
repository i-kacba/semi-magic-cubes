import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard8 : scan 257 = ⟨33,[⟨267,[⟨11,60⟩,⟨267,268⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard9 : scan 289 = ⟨34,[⟨309,[⟨5,66⟩,⟨309,310⟩]⟩,⟨318,[⟨41,72⟩,⟨318,319⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard10 : scan 321 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard11 : scan 353 = ⟨32,[]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard8
#print axioms OMA.WitnessGapJoin.shard9
#print axioms OMA.WitnessGapJoin.shard10
#print axioms OMA.WitnessGapJoin.shard11
