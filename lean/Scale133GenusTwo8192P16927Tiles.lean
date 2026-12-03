import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem small16927_16 : every (D16927.tileTest false) 16=true :=
  block_extend (D16927.tileTest false) 0 16 (by rfl) (by decide +kernel)

private theorem small16927_32 : every (D16927.tileTest false) 32=true :=
  block_extend (D16927.tileTest false) 16 16 small16927_16 (by decide +kernel)

private theorem small16927_48 : every (D16927.tileTest false) 48=true :=
  block_extend (D16927.tileTest false) 32 16 small16927_32 (by decide +kernel)

private theorem small16927_64 : every (D16927.tileTest false) 64=true :=
  block_extend (D16927.tileTest false) 48 16 small16927_48 (by decide +kernel)

private theorem small16927_80 : every (D16927.tileTest false) 80=true :=
  block_extend (D16927.tileTest false) 64 16 small16927_64 (by decide +kernel)

private theorem small16927_96 : every (D16927.tileTest false) 96=true :=
  block_extend (D16927.tileTest false) 80 16 small16927_80 (by decide +kernel)

private theorem small16927_112 : every (D16927.tileTest false) 112=true :=
  block_extend (D16927.tileTest false) 96 16 small16927_96 (by decide +kernel)

theorem small16927 : every (D16927.tileTest false) 128=true :=
  block_extend (D16927.tileTest false) 112 16 small16927_112 (by decide +kernel)

#print axioms small16927

private theorem large16927_16 : every (D16927.tileTest true) 16=true :=
  block_extend (D16927.tileTest true) 0 16 (by rfl) (by decide +kernel)

private theorem large16927_32 : every (D16927.tileTest true) 32=true :=
  block_extend (D16927.tileTest true) 16 16 large16927_16 (by decide +kernel)

private theorem large16927_48 : every (D16927.tileTest true) 48=true :=
  block_extend (D16927.tileTest true) 32 16 large16927_32 (by decide +kernel)

private theorem large16927_64 : every (D16927.tileTest true) 64=true :=
  block_extend (D16927.tileTest true) 48 16 large16927_48 (by decide +kernel)

private theorem large16927_80 : every (D16927.tileTest true) 80=true :=
  block_extend (D16927.tileTest true) 64 16 large16927_64 (by decide +kernel)

private theorem large16927_96 : every (D16927.tileTest true) 96=true :=
  block_extend (D16927.tileTest true) 80 16 large16927_80 (by decide +kernel)

private theorem large16927_112 : every (D16927.tileTest true) 112=true :=
  block_extend (D16927.tileTest true) 96 16 large16927_96 (by decide +kernel)

private theorem large16927_128 : every (D16927.tileTest true) 128=true :=
  block_extend (D16927.tileTest true) 112 16 large16927_112 (by decide +kernel)

theorem large16927 : every (D16927.tileTest true) 132=true :=
  block_extend (D16927.tileTest true) 128 4 large16927_128 (by decide +kernel)

#print axioms large16927


end OMA.SemiMagicCubes.Scale133Local.High
