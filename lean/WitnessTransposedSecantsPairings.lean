import WitnessTransposedSecants

/-! The two alternate pairings of the original complete rows. -/

namespace OMA.WitnessTransposedSecants

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pair02_checked : Aligned pair02 ∧ metrics pair02=[12,40,15,13,13,13] ∧ lifts pair02=[] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pair12_checked : Aligned pair12 ∧ metrics pair12=[12,40,15,13,13,12] ∧ lifts pair12=[] := by
  decide +kernel

end OMA.WitnessTransposedSecants

#print axioms OMA.WitnessTransposedSecants.pair02_checked
#print axioms OMA.WitnessTransposedSecants.pair12_checked
