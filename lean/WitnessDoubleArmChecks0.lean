import WitnessDoubleArmChecks

namespace OMA.WitnessDoubleArm

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked0 : (checks.take 5).all id=true := by decide +kernel

end OMA.WitnessDoubleArm

#print axioms OMA.WitnessDoubleArm.checked0
