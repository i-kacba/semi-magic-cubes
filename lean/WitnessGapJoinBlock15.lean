import WitnessGapJoin

/-! Kernel checks of saved consecutive cube differences. -/

namespace OMA.WitnessGapJoin

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard60 : scan 1921 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard61 : scan 1953 = ⟨33,[⟨1961,[⟨9,226⟩,⟨1961,1962⟩]⟩]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard62 : scan 1985 = ⟨32,[]⟩ := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard63 : scan 2017 = ⟨33,[⟨2022,[⟨38,231⟩,⟨2022,2023⟩]⟩]⟩ := by
  decide +kernel

end OMA.WitnessGapJoin

#print axioms OMA.WitnessGapJoin.shard60
#print axioms OMA.WitnessGapJoin.shard61
#print axioms OMA.WitnessGapJoin.shard62
#print axioms OMA.WitnessGapJoin.shard63
