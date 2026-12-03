import WitnessCommonCubeBand

/-! Complete intersections at scales 386 and 772. -/

namespace OMA.WitnessCommonCubeBand

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem first1 : firstPairs 1=marked 1 := by decide +kernel
theorem first2 : firstPairs 2=marked 2 := by decide +kernel

theorem joined1 : joined 1=marked 1 := by
  rw [joined,first1] <;> decide +kernel

theorem joined2 : joined 2=marked 2 := by
  rw [joined,first2] <;> decide +kernel

end OMA.WitnessCommonCubeBand

#print axioms OMA.WitnessCommonCubeBand.first1
#print axioms OMA.WitnessCommonCubeBand.first2
#print axioms OMA.WitnessCommonCubeBand.joined1
#print axioms OMA.WitnessCommonCubeBand.joined2
