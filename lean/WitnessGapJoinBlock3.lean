import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard12 : scan 385 = ⟨33,[⟨414,[⟨33,82⟩,⟨414,415⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard13 : scan 417 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard14 : scan 449 = ⟨34,[⟨456,[⟨47,90⟩,⟨66,97⟩,⟨456,457⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard15 : scan 481 = ⟨33,[⟨492,[⟨11,90⟩,⟨492,493⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard12
#print axioms OMA.WitnessGapJoin.shard13
#print axioms OMA.WitnessGapJoin.shard14
#print axioms OMA.WitnessGapJoin.shard15
