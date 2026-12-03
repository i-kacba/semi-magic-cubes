import WitnessIndependentAxesData

/-! Bounded certificate for rows 25 through 38 of the pair table. -/

namespace OMA.WitnessIndependentAxes.Data

open OMA.WitnessIndependentAxes

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checked2 : (((rowsRejected masks codes).drop 25).take 14).all id=true := by
  decide +kernel

end OMA.WitnessIndependentAxes.Data

#print axioms OMA.WitnessIndependentAxes.Data.checked2
