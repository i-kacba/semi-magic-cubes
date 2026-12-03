import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem small49297_16 : every (D49297.tileTest false) 16=true :=
  block_extend (D49297.tileTest false) 0 16 (by rfl) (by decide +kernel)

private theorem small49297_32 : every (D49297.tileTest false) 32=true :=
  block_extend (D49297.tileTest false) 16 16 small49297_16 (by decide +kernel)

private theorem small49297_48 : every (D49297.tileTest false) 48=true :=
  block_extend (D49297.tileTest false) 32 16 small49297_32 (by decide +kernel)

private theorem small49297_64 : every (D49297.tileTest false) 64=true :=
  block_extend (D49297.tileTest false) 48 16 small49297_48 (by decide +kernel)

private theorem small49297_80 : every (D49297.tileTest false) 80=true :=
  block_extend (D49297.tileTest false) 64 16 small49297_64 (by decide +kernel)

private theorem small49297_96 : every (D49297.tileTest false) 96=true :=
  block_extend (D49297.tileTest false) 80 16 small49297_80 (by decide +kernel)

private theorem small49297_112 : every (D49297.tileTest false) 112=true :=
  block_extend (D49297.tileTest false) 96 16 small49297_96 (by decide +kernel)

theorem small49297 : every (D49297.tileTest false) 128=true :=
  block_extend (D49297.tileTest false) 112 16 small49297_112 (by decide +kernel)

#print axioms small49297

private theorem large49297_16 : every (D49297.tileTest true) 16=true :=
  block_extend (D49297.tileTest true) 0 16 (by rfl) (by decide +kernel)

private theorem large49297_32 : every (D49297.tileTest true) 32=true :=
  block_extend (D49297.tileTest true) 16 16 large49297_16 (by decide +kernel)

private theorem large49297_48 : every (D49297.tileTest true) 48=true :=
  block_extend (D49297.tileTest true) 32 16 large49297_32 (by decide +kernel)

private theorem large49297_64 : every (D49297.tileTest true) 64=true :=
  block_extend (D49297.tileTest true) 48 16 large49297_48 (by decide +kernel)

private theorem large49297_80 : every (D49297.tileTest true) 80=true :=
  block_extend (D49297.tileTest true) 64 16 large49297_64 (by decide +kernel)

private theorem large49297_96 : every (D49297.tileTest true) 96=true :=
  block_extend (D49297.tileTest true) 80 16 large49297_80 (by decide +kernel)

private theorem large49297_112 : every (D49297.tileTest true) 112=true :=
  block_extend (D49297.tileTest true) 96 16 large49297_96 (by decide +kernel)

private theorem large49297_128 : every (D49297.tileTest true) 128=true :=
  block_extend (D49297.tileTest true) 112 16 large49297_112 (by decide +kernel)

private theorem large49297_144 : every (D49297.tileTest true) 144=true :=
  block_extend (D49297.tileTest true) 128 16 large49297_128 (by decide +kernel)

private theorem large49297_160 : every (D49297.tileTest true) 160=true :=
  block_extend (D49297.tileTest true) 144 16 large49297_144 (by decide +kernel)

private theorem large49297_176 : every (D49297.tileTest true) 176=true :=
  block_extend (D49297.tileTest true) 160 16 large49297_160 (by decide +kernel)

private theorem large49297_192 : every (D49297.tileTest true) 192=true :=
  block_extend (D49297.tileTest true) 176 16 large49297_176 (by decide +kernel)

private theorem large49297_208 : every (D49297.tileTest true) 208=true :=
  block_extend (D49297.tileTest true) 192 16 large49297_192 (by decide +kernel)

private theorem large49297_224 : every (D49297.tileTest true) 224=true :=
  block_extend (D49297.tileTest true) 208 16 large49297_208 (by decide +kernel)

private theorem large49297_240 : every (D49297.tileTest true) 240=true :=
  block_extend (D49297.tileTest true) 224 16 large49297_224 (by decide +kernel)

private theorem large49297_256 : every (D49297.tileTest true) 256=true :=
  block_extend (D49297.tileTest true) 240 16 large49297_240 (by decide +kernel)

private theorem large49297_272 : every (D49297.tileTest true) 272=true :=
  block_extend (D49297.tileTest true) 256 16 large49297_256 (by decide +kernel)

private theorem large49297_288 : every (D49297.tileTest true) 288=true :=
  block_extend (D49297.tileTest true) 272 16 large49297_272 (by decide +kernel)

private theorem large49297_304 : every (D49297.tileTest true) 304=true :=
  block_extend (D49297.tileTest true) 288 16 large49297_288 (by decide +kernel)

private theorem large49297_320 : every (D49297.tileTest true) 320=true :=
  block_extend (D49297.tileTest true) 304 16 large49297_304 (by decide +kernel)

private theorem large49297_336 : every (D49297.tileTest true) 336=true :=
  block_extend (D49297.tileTest true) 320 16 large49297_320 (by decide +kernel)

private theorem large49297_352 : every (D49297.tileTest true) 352=true :=
  block_extend (D49297.tileTest true) 336 16 large49297_336 (by decide +kernel)

private theorem large49297_368 : every (D49297.tileTest true) 368=true :=
  block_extend (D49297.tileTest true) 352 16 large49297_352 (by decide +kernel)

theorem large49297 : every (D49297.tileTest true) 384=true :=
  block_extend (D49297.tileTest true) 368 16 large49297_368 (by decide +kernel)

#print axioms large49297


end OMA.SemiMagicCubes.Scale133Local.High
