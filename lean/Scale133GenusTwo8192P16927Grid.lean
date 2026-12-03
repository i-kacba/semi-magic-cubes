import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem grid16927_1 : every (D16927.grid) 1=true :=
  block_extend (D16927.grid) 0 1 (by rfl) (by decide +kernel)

private theorem grid16927_2 : every (D16927.grid) 2=true :=
  block_extend (D16927.grid) 1 1 grid16927_1 (by decide +kernel)

private theorem grid16927_3 : every (D16927.grid) 3=true :=
  block_extend (D16927.grid) 2 1 grid16927_2 (by decide +kernel)

theorem grid16927 : every (D16927.grid) 4=true :=
  block_extend (D16927.grid) 3 1 grid16927_3 (by decide +kernel)

#print axioms grid16927


end OMA.SemiMagicCubes.Scale133Local.High
