import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard48 : scan 1537 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard49 : scan 1569 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard50 : scan 1601 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard51 : scan 1633 = ⟨32,[]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard48
#print axioms OMA.WitnessGapJoin.shard49
#print axioms OMA.WitnessGapJoin.shard50
#print axioms OMA.WitnessGapJoin.shard51
