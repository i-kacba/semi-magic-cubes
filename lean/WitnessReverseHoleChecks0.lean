import WitnessReverseHoleChecks

/-! Kernel checks for five of the ten source curves. -/

namespace OMA.WitnessReverseHole

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked0 : ((checks.drop 0).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked1 : ((checks.drop 1).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked2 : ((checks.drop 2).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked3 : ((checks.drop 3).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked4 : ((checks.drop 4).take 1).all id=true := by decide +kernel

end OMA.WitnessReverseHole

#print axioms OMA.WitnessReverseHole.checked0
#print axioms OMA.WitnessReverseHole.checked1
#print axioms OMA.WitnessReverseHole.checked2
#print axioms OMA.WitnessReverseHole.checked3
#print axioms OMA.WitnessReverseHole.checked4
