import Scale133GenusTwo8192P1999Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem small1999_16 : every (D1999.tileTest false) 16=true :=
  block_extend (D1999.tileTest false) 0 16 (by rfl) (by decide +kernel)

theorem small1999 : every (D1999.tileTest false) 24=true :=
  block_extend (D1999.tileTest false) 16 8 small1999_16 (by decide +kernel)

#print axioms small1999

private theorem large1999_16 : every (D1999.tileTest true) 16=true :=
  block_extend (D1999.tileTest true) 0 16 (by rfl) (by decide +kernel)

private theorem large1999_32 : every (D1999.tileTest true) 32=true :=
  block_extend (D1999.tileTest true) 16 16 large1999_16 (by decide +kernel)

private theorem large1999_48 : every (D1999.tileTest true) 48=true :=
  block_extend (D1999.tileTest true) 32 16 large1999_32 (by decide +kernel)

private theorem large1999_64 : every (D1999.tileTest true) 64=true :=
  block_extend (D1999.tileTest true) 48 16 large1999_48 (by decide +kernel)

private theorem large1999_80 : every (D1999.tileTest true) 80=true :=
  block_extend (D1999.tileTest true) 64 16 large1999_64 (by decide +kernel)

theorem large1999 : every (D1999.tileTest true) 86=true :=
  block_extend (D1999.tileTest true) 80 6 large1999_80 (by decide +kernel)

#print axioms large1999


end OMA.SemiMagicCubes.Scale133Local.High
