import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard44 : scan 1409 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard45 : scan 1441 = ⟨34,[⟨1457,[⟨89,192⟩,⟨1457,1458⟩]⟩,⟨1461,[⟨144,211⟩,⟨1461,1462⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard46 : scan 1473 = ⟨34,[⟨1476,[⟨224,261⟩,⟨1476,1477⟩]⟩,⟨1486,[⟨25,188⟩,⟨1486,1487⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard47 : scan 1505 = ⟨32,[]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard44
#print axioms OMA.WitnessGapJoin.shard45
#print axioms OMA.WitnessGapJoin.shard46
#print axioms OMA.WitnessGapJoin.shard47
