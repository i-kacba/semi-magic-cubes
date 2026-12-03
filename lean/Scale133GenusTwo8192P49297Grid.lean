import Scale133GenusTwo8192P49297GridPart0
import Scale133GenusTwo8192P49297GridPart1

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem grid49297Through8 : every (D49297.grid) 8=true :=
  block_extend (D49297.grid) 0 8 (by rfl) grid49297Part0

theorem grid49297 : every (D49297.grid) 16=true :=
  block_extend (D49297.grid) 8 8 grid49297Through8 grid49297Part1

#print axioms grid49297


end OMA.SemiMagicCubes.Scale133Local.High
