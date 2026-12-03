import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard24 : scan 769 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard25 : scan 801 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard26 : scan 833 = ⟨35,[⟨833,[⟨105,148⟩,⟨833,834⟩]⟩,⟨852,[⟨186,205⟩,⟨852,853⟩]⟩,⟨858,[⟨78,139⟩,⟨858,859⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard27 : scan 865 = ⟨34,[⟨866,[⟨324,331⟩,⟨866,867⟩]⟩,⟨895,[⟨7,134⟩,⟨895,896⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard24
#print axioms OMA.WitnessGapJoin.shard25
#print axioms OMA.WitnessGapJoin.shard26
#print axioms OMA.WitnessGapJoin.shard27
