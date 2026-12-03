import WitnessIndependentAxesData

/-! Bounded certificate for rows 73 through 94 of the pair table. -/

namespace OMA.WitnessIndependentAxes.Data

open OMA.WitnessIndependentAxes

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checked5 : (((rowsRejected masks codes).drop 73).take 22).all id=true := by
  decide +kernel

end OMA.WitnessIndependentAxes.Data

#print axioms OMA.WitnessIndependentAxes.Data.checked5
