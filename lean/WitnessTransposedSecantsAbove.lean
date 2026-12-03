import WitnessTransposedSecantsEvidence

/-! Extreme-pair translate of the upper R34 control. -/

namespace OMA.WitnessTransposedSecants

open OMA.WitnessRankTwo (Point)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem above_checked : Aligned above ∧ metrics above=[12,40,15,15,13,13] ∧ lifts above=[] := by
  decide +kernel

def aboveExample : Point :=
  (9002284995407660861578747019/12405294161815242734762670,
   826933674123715472284751/5467295796304646423430)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem above_control : Control above aboveExample 2 ∧ inputDenominator above=2269 ∧
    forced above aboveExample=
      3028768413245091301565988728190276185151033721324845726451790302836385751/
      163424706356876249553452746365135881225640477730472512796327607000 := by
  decide +kernel

theorem above_support_false : ¬ DenominatorSupport above :=
  support_false above_checked.1 above_control.1

end OMA.WitnessTransposedSecants

#print axioms OMA.WitnessTransposedSecants.above_checked
#print axioms OMA.WitnessTransposedSecants.above_control
#print axioms OMA.WitnessTransposedSecants.above_support_false
