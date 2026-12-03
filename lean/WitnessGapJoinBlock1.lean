import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard4 : scan 129 = ⟨33,[⟨151,[⟨4,41⟩,⟨151,152⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard5 : scan 161 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard6 : scan 193 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard7 : scan 225 = ⟨35,[⟨225,[⟨17,54⟩,⟨24,55⟩,⟨225,226⟩]⟩,⟨239,[⟨87,94⟩,⟨239,240⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard4
#print axioms OMA.WitnessGapJoin.shard5
#print axioms OMA.WitnessGapJoin.shard6
#print axioms OMA.WitnessGapJoin.shard7
