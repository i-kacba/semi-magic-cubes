import WitnessTransposedSecantsEvidence

/-! Extreme-pair translate of the lower R34 control. -/

namespace OMA.WitnessTransposedSecants

open OMA.WitnessRankTwo (Point)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem below_checked : Aligned below ∧ metrics below=[12,40,13,13,11,11] ∧ lifts below=[] := by
  decide +kernel

def belowExample : Point := (1667925685/2187324,1640559997/2187324)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem below_control : Control below belowExample 43 ∧ inputDenominator below=18 ∧
    forced below belowExample=4482390732771501883075533517/10465002937649548224 := by
  decide +kernel

theorem below_support_false : ¬ DenominatorSupport below :=
  support_false below_checked.1 below_control.1

end OMA.WitnessTransposedSecants

#print axioms OMA.WitnessTransposedSecants.below_checked
#print axioms OMA.WitnessTransposedSecants.below_control
#print axioms OMA.WitnessTransposedSecants.below_support_false
