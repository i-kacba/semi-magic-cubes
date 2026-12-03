import WitnessTwoShiftBand

/-! Denominator blocks from 2 through 37. -/

namespace OMA.WitnessTwoShiftBand

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem low0 : BlockCheck 2 18 0 := by decide +kernel
theorem low1 : BlockCheck 11 18 0 := by decide +kernel
theorem low2 : BlockCheck 20 18 0 := by decide +kernel
theorem low3 : BlockCheck 29 18 0 := by decide +kernel

end OMA.WitnessTwoShiftBand

#print axioms OMA.WitnessTwoShiftBand.low0
#print axioms OMA.WitnessTwoShiftBand.low1
#print axioms OMA.WitnessTwoShiftBand.low2
#print axioms OMA.WitnessTwoShiftBand.low3
