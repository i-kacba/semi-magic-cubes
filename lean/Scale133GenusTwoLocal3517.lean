import Scale133GenusTwoLocal3517Cover
import Scale133GenusTwoLocal3517Walk
import Scale133GenusTwoLocal3517Shift
import Scale133GenusTwoLocal3517Rows

namespace OMA.SemiMagicCubes.Scale133Local

theorem valid3517 : sieve3517.Valid := by
  constructor
  · constructor
    · decide +kernel
    · decide +kernel
    · rw [WeierstrassCurve.Affine.nonsingular_iff]
      constructor
      · rw [WeierstrassCurve.Affine.equation_iff]; decide +kernel
      · right; decide +kernel
    · rw [WeierstrassCurve.Affine.nonsingular_iff]
      constructor
      · rw [WeierstrassCurve.Affine.equation_iff]; decide +kernel
      · right; decide +kernel
    · exact checked3517_squareTest_3517
    · exact checked3517_coverTest_3517
    · exact checked3517_walkTest_3455
    · exact checked3517_shiftTest_3456
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact checked3517_cubeTest_3517
  · exact checked3517_rowTest_3517

#print axioms valid3517

end OMA.SemiMagicCubes.Scale133Local
