import WitnessReverseHole

/-! Split the finite replay by source curve. -/

namespace OMA.WitnessReverseHole

def aligned (s : Strip) : Bool :=
  let d := s.second.1^3-s.first.1^3
  decide (s.second.2.1^3-s.first.2.1^3=d ∧ s.second.2.2^3-s.first.2.2^3=d)

def checks : List Bool := OMA.WitnessMixedDoubles.scope.map fun g =>
  (stripsFrom g).all fun s => aligned s && testStrip s

end OMA.WitnessReverseHole
