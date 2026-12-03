import Scale133GenusTwo8192P4789Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem grid4789 : every (D4789.grid) 1=true :=
  block_extend (D4789.grid) 0 1 (by rfl) (by decide +kernel)

#print axioms grid4789


end OMA.SemiMagicCubes.Scale133Local.High
