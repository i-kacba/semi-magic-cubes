import Scale133GenusTwo8192P7393Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem small7393_16 : every (D7393.tileTest false) 16=true :=
  block_extend (D7393.tileTest false) 0 16 (by rfl) (by decide +kernel)

private theorem small7393_32 : every (D7393.tileTest false) 32=true :=
  block_extend (D7393.tileTest false) 16 16 small7393_16 (by decide +kernel)

private theorem small7393_48 : every (D7393.tileTest false) 48=true :=
  block_extend (D7393.tileTest false) 32 16 small7393_32 (by decide +kernel)

private theorem small7393_64 : every (D7393.tileTest false) 64=true :=
  block_extend (D7393.tileTest false) 48 16 small7393_48 (by decide +kernel)

private theorem small7393_80 : every (D7393.tileTest false) 80=true :=
  block_extend (D7393.tileTest false) 64 16 small7393_64 (by decide +kernel)

theorem small7393 : every (D7393.tileTest false) 84=true :=
  block_extend (D7393.tileTest false) 80 4 small7393_80 (by decide +kernel)

#print axioms small7393

private theorem large7393_16 : every (D7393.tileTest true) 16=true :=
  block_extend (D7393.tileTest true) 0 16 (by rfl) (by decide +kernel)

private theorem large7393_32 : every (D7393.tileTest true) 32=true :=
  block_extend (D7393.tileTest true) 16 16 large7393_16 (by decide +kernel)

private theorem large7393_48 : every (D7393.tileTest true) 48=true :=
  block_extend (D7393.tileTest true) 32 16 large7393_32 (by decide +kernel)

private theorem large7393_64 : every (D7393.tileTest true) 64=true :=
  block_extend (D7393.tileTest true) 48 16 large7393_48 (by decide +kernel)

private theorem large7393_80 : every (D7393.tileTest true) 80=true :=
  block_extend (D7393.tileTest true) 64 16 large7393_64 (by decide +kernel)

theorem large7393 : every (D7393.tileTest true) 88=true :=
  block_extend (D7393.tileTest true) 80 8 large7393_80 (by decide +kernel)

#print axioms large7393


end OMA.SemiMagicCubes.Scale133Local.High
