import WitnessIndependentAxesData

/-! Bounded certificate for rows 124 through 176 of the pair table. -/

namespace OMA.WitnessIndependentAxes.Data

open OMA.WitnessIndependentAxes

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checked7 : (((rowsRejected masks codes).drop 124).take 53).all id=true := by
  decide +kernel

end OMA.WitnessIndependentAxes.Data

#print axioms OMA.WitnessIndependentAxes.Data.checked7
