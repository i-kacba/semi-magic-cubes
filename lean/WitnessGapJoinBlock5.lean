import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard20 : scan 641 = ⟨33,[⟨666,[⟨53,114⟩,⟨666,667⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard21 : scan 673 = ⟨34,[⟨692,[⟨35,114⟩,⟨692,693⟩]⟩,⟨699,[⟨96,133⟩,⟨699,700⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard22 : scan 705 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard23 : scan 737 = ⟨33,[⟨749,[⟨56,123⟩,⟨749,750⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard20
#print axioms OMA.WitnessGapJoin.shard21
#print axioms OMA.WitnessGapJoin.shard22
#print axioms OMA.WitnessGapJoin.shard23
