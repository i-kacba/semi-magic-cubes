import Scale133GenusTwo8192P7393Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem grid7393 : every (D7393.grid) 1=true :=
  block_extend (D7393.grid) 0 1 (by rfl) (by decide +kernel)

#print axioms grid7393


end OMA.SemiMagicCubes.Scale133Local.High
