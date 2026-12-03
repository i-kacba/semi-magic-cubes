import WitnessCommonCubeBandFirst
import WitnessCommonCubeBandLast

/-! Any positive third column in the stated common-scale band repeats a cell. -/

namespace OMA.WitnessCommonCubeBand

theorem exact_gaps : D0=82878352291 ∧ D1=11727419512221 := by decide +kernel

theorem joined_band {m : ℕ} (hlo : 1 ≤ m) (hhi : m ≤ 4) : joined m=marked m := by
  interval_cases m
  · exact joined1
  · exact joined2
  · exact joined3
  · exact joined4

theorem repeats_in_band {m : ℕ} (hlo : 1 ≤ m) (hhi : m ≤ 4)
    {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (dx : x.den ∣ scale m) (dy : y.den ∣ scale m) (dz : z.den ∣ scale m)
    (hxy : x^3+(D0:ℚ)/386^3=y^3) (hyz : y^3+(D1:ℚ)/386^3=z^3) :
    x=3 ∨ x=22 :=
  repeats_of_joined_marked (by omega) (joined_band hlo hhi) hx hy hz dx dy dz hxy hyz

end OMA.WitnessCommonCubeBand

#print axioms OMA.WitnessCommonCubeBand.exact_gaps
#print axioms OMA.WitnessCommonCubeBand.joined_band
#print axioms OMA.WitnessCommonCubeBand.repeats_in_band
