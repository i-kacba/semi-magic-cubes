import Scale133GenusTwo8192P4789Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem small4789_16 : every (D4789.tileTest false) 16=true :=
  block_extend (D4789.tileTest false) 0 16 (by rfl) (by decide +kernel)

private theorem small4789_32 : every (D4789.tileTest false) 32=true :=
  block_extend (D4789.tileTest false) 16 16 small4789_16 (by decide +kernel)

private theorem small4789_48 : every (D4789.tileTest false) 48=true :=
  block_extend (D4789.tileTest false) 32 16 small4789_32 (by decide +kernel)

theorem small4789 : every (D4789.tileTest false) 64=true :=
  block_extend (D4789.tileTest false) 48 16 small4789_48 (by decide +kernel)

#print axioms small4789

private theorem large4789_16 : every (D4789.tileTest true) 16=true :=
  block_extend (D4789.tileTest true) 0 16 (by rfl) (by decide +kernel)

private theorem large4789_32 : every (D4789.tileTest true) 32=true :=
  block_extend (D4789.tileTest true) 16 16 large4789_16 (by decide +kernel)

private theorem large4789_48 : every (D4789.tileTest true) 48=true :=
  block_extend (D4789.tileTest true) 32 16 large4789_32 (by decide +kernel)

private theorem large4789_64 : every (D4789.tileTest true) 64=true :=
  block_extend (D4789.tileTest true) 48 16 large4789_48 (by decide +kernel)

theorem large4789 : every (D4789.tileTest true) 75=true :=
  block_extend (D4789.tileTest true) 64 11 large4789_64 (by decide +kernel)

#print axioms large4789


end OMA.SemiMagicCubes.Scale133Local.High
