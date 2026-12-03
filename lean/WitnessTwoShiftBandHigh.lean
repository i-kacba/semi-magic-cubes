import WitnessTwoShiftBandLow
import WitnessTwoShiftBandControl

/-! Complete denominator window around the positive secant and the combined exclusion. -/

namespace OMA.WitnessTwoShiftBand

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem high385 :
    (reps (small 385)).length=2 ∧ primitivePairs 385=[] := by
  decide +kernel

theorem high386 :
    (reps (small 386)).length=3 ∧ primitivePairs 386=[(4387,8859)] := by
  decide +kernel

theorem high387 :
    (reps (small 387)).length=2 ∧ primitivePairs 387=[] := by
  decide +kernel

theorem control_forced :
    forced 386 4387=358356953054115 ∧
      WitnessTransposedSecants.forced rowSetup picked=358356953054115/57512456 := by
  decide +kernel

theorem high_checked {d : ℕ} (hl : 385≤d) (hu : d≤387) : rejects d=true := by
  interval_cases d
  · simp [rejects,high385.2]
  · rw [rejects,high386.2] <;> decide +kernel
  · simp [rejects,high387.2]

theorem no_completion_in_bands {x y z : ℚ}
    (hb : (2≤x.den ∧ x.den≤64) ∨ (385≤x.den ∧ x.den≤387))
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (he : x^3+(H:ℚ)=y^3) (hf : x^3+(K:ℚ)=z^3) : False := by
  rcases hb with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · exact no_rational_of_checked (low_checked hl hu) hx hy hz he hf
  · exact no_rational_of_checked (high_checked hl hu) hx hy hz he hf

end OMA.WitnessTwoShiftBand

#print axioms OMA.WitnessTwoShiftBand.high385
#print axioms OMA.WitnessTwoShiftBand.high386
#print axioms OMA.WitnessTwoShiftBand.high387
#print axioms OMA.WitnessTwoShiftBand.control_forced
#print axioms OMA.WitnessTwoShiftBand.high_checked
#print axioms OMA.WitnessTwoShiftBand.no_completion_in_bands
