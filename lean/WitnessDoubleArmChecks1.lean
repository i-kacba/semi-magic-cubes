import WitnessDoubleArmChecks

namespace OMA.WitnessDoubleArm

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked1 : (checks.drop 5).all id=true := by decide +kernel

end OMA.WitnessDoubleArm

#print axioms OMA.WitnessDoubleArm.checked1
