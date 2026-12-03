import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes16927Part4_256 : every (fun i => D16927.cubeTest (16384+i)) 256=true :=
  block_extend (fun i => D16927.cubeTest (16384+i)) 0 256 (by rfl) (by decide +kernel)

private theorem cubes16927Part4_512 : every (fun i => D16927.cubeTest (16384+i)) 512=true :=
  block_extend (fun i => D16927.cubeTest (16384+i)) 256 256 cubes16927Part4_256 (by decide +kernel)

theorem cubes16927Part4 : every (fun i => D16927.cubeTest (16384+i)) 543=true :=
  block_extend (fun i => D16927.cubeTest (16384+i)) 512 31 cubes16927Part4_512 (by decide +kernel)

#print axioms cubes16927Part4


end OMA.SemiMagicCubes.Scale133Local.High
