import Scale133GenusTwo8192P1999Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem grid1999 : every (D1999.grid) 1=true :=
  block_extend (D1999.grid) 0 1 (by rfl) (by decide +kernel)

#print axioms grid1999


end OMA.SemiMagicCubes.Scale133Local.High
