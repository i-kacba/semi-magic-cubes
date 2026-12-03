import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem cubes49297Part3 : every (fun i => D49297.cubeTest (49152+i)) 145=true :=
  block_extend (fun i => D49297.cubeTest (49152+i)) 0 145 (by rfl) (by decide +kernel)

#print axioms cubes49297Part3


end OMA.SemiMagicCubes.Scale133Local.High
