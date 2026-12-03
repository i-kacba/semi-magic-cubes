import WitnessTwoShiftBandLowFirst

/-! Remaining low blocks and their full denominator scope. -/

namespace OMA.WitnessTwoShiftBand

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem low4 : BlockCheck 38 18 0 := by decide +kernel
theorem low5 : BlockCheck 47 18 0 := by decide +kernel
theorem low6 : BlockCheck 56 18 0 := by decide +kernel

theorem low_checked {d : ℕ} (hl : 2≤d) (hu : d≤64) : rejects d=true := by
  have hr :
    (2≤d ∧ d<11) ∨ (11≤d ∧ d<20) ∨ (20≤d ∧ d<29) ∨ (29≤d ∧ d<38) ∨
      (38≤d ∧ d<47) ∨ (47≤d ∧ d<56) ∨ (56≤d ∧ d<65) := by omega
  rcases hr with h | h | h | h | h | h | h
  · exact reject_in_block low0 h.1 h.2
  · exact reject_in_block low1 h.1 h.2
  · exact reject_in_block low2 h.1 h.2
  · exact reject_in_block low3 h.1 h.2
  · exact reject_in_block low4 h.1 h.2
  · exact reject_in_block low5 h.1 h.2
  · exact reject_in_block low6 h.1 h.2

end OMA.WitnessTwoShiftBand

#print axioms OMA.WitnessTwoShiftBand.low4
#print axioms OMA.WitnessTwoShiftBand.low5
#print axioms OMA.WitnessTwoShiftBand.low6
#print axioms OMA.WitnessTwoShiftBand.low_checked
