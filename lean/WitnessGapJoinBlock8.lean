import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard32 : scan 1025 = ⟨34,[⟨1046,[⟨54,151⟩,⟨1046,1047⟩]⟩,⟨1047,[⟨284,297⟩,⟨1047,1048⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard33 : scan 1057 = ⟨33,[⟨1069,[⟨157,194⟩,⟨1069,1070⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard34 : scan 1089 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard35 : scan 1121 = ⟨32,[]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard32
#print axioms OMA.WitnessGapJoin.shard33
#print axioms OMA.WitnessGapJoin.shard34
#print axioms OMA.WitnessGapJoin.shard35
