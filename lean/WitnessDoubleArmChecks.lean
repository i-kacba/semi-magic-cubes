import WitnessDoubleArm

/-! Exact ninth-value checks, split by the R47 source curve. -/

namespace OMA.WitnessDoubleArm

def checks : List Bool :=
  OMA.WitnessMixedDoubles.scope.map fun g =>
    (chartsFrom (OMA.WitnessReverseHole.stripsFrom g)).all rejected

end OMA.WitnessDoubleArm
