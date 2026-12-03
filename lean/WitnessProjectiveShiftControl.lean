import WitnessProjectiveShiftCertified

/-! A positive common direction for which the physical scale is a noncube. -/

namespace OMA.WitnessProjectiveShift.Control

def examplePair : Pair := ⟨(32,135,183),(129,166,202)⟩
def ray : Triple := (1,1571292522/873692801,2059354110/873692801)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem catalogue_membership : examplePair ∈ catalogueCases := by decide +kernel

theorem second_chord : ray ∈ stageTwo examplePair := by decide +kernel

theorem exact_scale : scalar examplePair ray = 666923885582390779688598401/1323333965340399377521 := by decide +kernel

theorem positive_unliftable :
    positiveDirection ray ∧ value (H examplePair) (K examplePair) ray=0 ∧
    ¬ ∃ x : ℚ, gaps (x,x*ray.2.1,x*ray.2.2)=(H examplePair,K examplePair) := by
  have hc : examplePair ∈ cases := List.mem_append_right _ catalogue_membership
  have hr : ray ∈ fresh examplePair := List.mem_append_right _ second_chord
  have hp : positiveDirection ray := by unfold positiveDirection; decide +kernel
  exact ⟨hp,direction_on hc hr,no_physical_lift hc hr hp⟩

end OMA.WitnessProjectiveShift.Control

#print axioms OMA.WitnessProjectiveShift.Control.catalogue_membership
#print axioms OMA.WitnessProjectiveShift.Control.second_chord
#print axioms OMA.WitnessProjectiveShift.Control.exact_scale
#print axioms OMA.WitnessProjectiveShift.Control.positive_unliftable
