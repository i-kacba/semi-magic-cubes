import WitnessIndependentAxesData

/-! Bounded certificate for rows 55 through 72 of the pair table. -/

namespace OMA.WitnessIndependentAxes.Data

open OMA.WitnessIndependentAxes

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checked4 : (((rowsRejected masks codes).drop 55).take 18).all id=true := by
  decide +kernel

end OMA.WitnessIndependentAxes.Data

#print axioms OMA.WitnessIndependentAxes.Data.checked4
