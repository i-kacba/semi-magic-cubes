import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard16 : scan 513 = ⟨34,[⟨530,[⟨197,204⟩,⟨530,531⟩]⟩,⟨534,[⟨113,132⟩,⟨534,535⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard17 : scan 545 = ⟨33,[⟨551,[⟨6,97⟩,⟨551,552⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard18 : scan 577 = ⟨34,[⟨590,[⟨36,103⟩,⟨590,591⟩]⟩,⟨605,[⟨45,106⟩,⟨605,606⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard19 : scan 609 = ⟨31,[]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard16
#print axioms OMA.WitnessGapJoin.shard17
#print axioms OMA.WitnessGapJoin.shard18
#print axioms OMA.WitnessGapJoin.shard19
