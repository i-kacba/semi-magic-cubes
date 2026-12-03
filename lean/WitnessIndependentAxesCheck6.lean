import WitnessIndependentAxesData

/-! Bounded certificate for rows 95 through 123 of the pair table. -/

namespace OMA.WitnessIndependentAxes.Data

open OMA.WitnessIndependentAxes

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checked6 : (((rowsRejected masks codes).drop 95).take 29).all id=true := by
  decide +kernel

end OMA.WitnessIndependentAxes.Data

#print axioms OMA.WitnessIndependentAxes.Data.checked6
