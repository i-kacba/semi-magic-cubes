import WitnessCommonCubeBand

/-! Complete intersections at scales 1158 and 1544. -/

namespace OMA.WitnessCommonCubeBand

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem first3 : firstPairs 3=marked 3 := by decide +kernel
theorem first4 : firstPairs 4=marked 4 := by decide +kernel

theorem joined3 : joined 3=marked 3 := by
  rw [joined,first3] <;> decide +kernel

theorem joined4 : joined 4=marked 4 := by
  rw [joined,first4] <;> decide +kernel

end OMA.WitnessCommonCubeBand

#print axioms OMA.WitnessCommonCubeBand.first3
#print axioms OMA.WitnessCommonCubeBand.first4
#print axioms OMA.WitnessCommonCubeBand.joined3
#print axioms OMA.WitnessCommonCubeBand.joined4
