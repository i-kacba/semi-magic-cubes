import WitnessReverseHoleChecks

/-! Kernel checks for five of the ten source curves. -/

namespace OMA.WitnessReverseHole

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked5 : ((checks.drop 5).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked6 : ((checks.drop 6).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked7 : ((checks.drop 7).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked8 : ((checks.drop 8).take 1).all id=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked9 : ((checks.drop 9).take 1).all id=true := by decide +kernel

end OMA.WitnessReverseHole

#print axioms OMA.WitnessReverseHole.checked5
#print axioms OMA.WitnessReverseHole.checked6
#print axioms OMA.WitnessReverseHole.checked7
#print axioms OMA.WitnessReverseHole.checked8
#print axioms OMA.WitnessReverseHole.checked9
