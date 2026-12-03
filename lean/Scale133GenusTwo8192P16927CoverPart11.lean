import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem cover16927Part11 : every (fun i => D16927.tileCover (16896+i)) 31=true :=
  block_extend (fun i => D16927.tileCover (16896+i)) 0 31 (by rfl) (by decide +kernel)

#print axioms cover16927Part11


end OMA.SemiMagicCubes.Scale133Local.High
