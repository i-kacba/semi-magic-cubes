import Scale133GenusTwo8192P49297Data
import Scale133GenusTwo8192Saturation

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private def axisDigits49297_0 : Blocks := (.fork (.fork (.fork (.leaf 0x307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000) (.leaf 0x0)) (.fork (.leaf 0x0) (.leaf 0x0))) (.fork (.fork (.leaf 0x307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000307f60ee905dc0ccf03b20aa50198088b0f7e06610d5404470b3a022d0910000) (.leaf 0x0)) (.fork (.leaf 0x0) (.leaf 0x0))))
private def axisDigits49297 : Blocks := axisDigits49297_0

private theorem axis49297_false_false_16 : every (D49297.axisCheck axisDigits49297 false false) 16=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 0 16 (by rfl) (by decide +kernel)

private theorem axis49297_false_false_32 : every (D49297.axisCheck axisDigits49297 false false) 32=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 16 16 axis49297_false_false_16 (by decide +kernel)

private theorem axis49297_false_false_48 : every (D49297.axisCheck axisDigits49297 false false) 48=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 32 16 axis49297_false_false_32 (by decide +kernel)

private theorem axis49297_false_false_64 : every (D49297.axisCheck axisDigits49297 false false) 64=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 48 16 axis49297_false_false_48 (by decide +kernel)

private theorem axis49297_false_false_80 : every (D49297.axisCheck axisDigits49297 false false) 80=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 64 16 axis49297_false_false_64 (by decide +kernel)

private theorem axis49297_false_false_96 : every (D49297.axisCheck axisDigits49297 false false) 96=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 80 16 axis49297_false_false_80 (by decide +kernel)

private theorem axis49297_false_false_112 : every (D49297.axisCheck axisDigits49297 false false) 112=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 96 16 axis49297_false_false_96 (by decide +kernel)

theorem axis49297_false_false : every (D49297.axisCheck axisDigits49297 false false) 128=true :=
  block_extend (D49297.axisCheck axisDigits49297 false false) 112 16 axis49297_false_false_112 (by decide +kernel)

#print axioms axis49297_false_false

private theorem axis49297_false_true_16 : every (D49297.axisCheck axisDigits49297 false true) 16=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 0 16 (by rfl) (by decide +kernel)

private theorem axis49297_false_true_32 : every (D49297.axisCheck axisDigits49297 false true) 32=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 16 16 axis49297_false_true_16 (by decide +kernel)

private theorem axis49297_false_true_48 : every (D49297.axisCheck axisDigits49297 false true) 48=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 32 16 axis49297_false_true_32 (by decide +kernel)

private theorem axis49297_false_true_64 : every (D49297.axisCheck axisDigits49297 false true) 64=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 48 16 axis49297_false_true_48 (by decide +kernel)

private theorem axis49297_false_true_80 : every (D49297.axisCheck axisDigits49297 false true) 80=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 64 16 axis49297_false_true_64 (by decide +kernel)

private theorem axis49297_false_true_96 : every (D49297.axisCheck axisDigits49297 false true) 96=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 80 16 axis49297_false_true_80 (by decide +kernel)

private theorem axis49297_false_true_112 : every (D49297.axisCheck axisDigits49297 false true) 112=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 96 16 axis49297_false_true_96 (by decide +kernel)

theorem axis49297_false_true : every (D49297.axisCheck axisDigits49297 false true) 128=true :=
  block_extend (D49297.axisCheck axisDigits49297 false true) 112 16 axis49297_false_true_112 (by decide +kernel)

#print axioms axis49297_false_true

private theorem axis49297_true_false_16 : every (D49297.axisCheck axisDigits49297 true false) 16=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 0 16 (by rfl) (by decide +kernel)

private theorem axis49297_true_false_32 : every (D49297.axisCheck axisDigits49297 true false) 32=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 16 16 axis49297_true_false_16 (by decide +kernel)

private theorem axis49297_true_false_48 : every (D49297.axisCheck axisDigits49297 true false) 48=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 32 16 axis49297_true_false_32 (by decide +kernel)

private theorem axis49297_true_false_64 : every (D49297.axisCheck axisDigits49297 true false) 64=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 48 16 axis49297_true_false_48 (by decide +kernel)

private theorem axis49297_true_false_80 : every (D49297.axisCheck axisDigits49297 true false) 80=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 64 16 axis49297_true_false_64 (by decide +kernel)

private theorem axis49297_true_false_96 : every (D49297.axisCheck axisDigits49297 true false) 96=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 80 16 axis49297_true_false_80 (by decide +kernel)

private theorem axis49297_true_false_112 : every (D49297.axisCheck axisDigits49297 true false) 112=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 96 16 axis49297_true_false_96 (by decide +kernel)

private theorem axis49297_true_false_128 : every (D49297.axisCheck axisDigits49297 true false) 128=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 112 16 axis49297_true_false_112 (by decide +kernel)

private theorem axis49297_true_false_144 : every (D49297.axisCheck axisDigits49297 true false) 144=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 128 16 axis49297_true_false_128 (by decide +kernel)

private theorem axis49297_true_false_160 : every (D49297.axisCheck axisDigits49297 true false) 160=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 144 16 axis49297_true_false_144 (by decide +kernel)

private theorem axis49297_true_false_176 : every (D49297.axisCheck axisDigits49297 true false) 176=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 160 16 axis49297_true_false_160 (by decide +kernel)

private theorem axis49297_true_false_192 : every (D49297.axisCheck axisDigits49297 true false) 192=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 176 16 axis49297_true_false_176 (by decide +kernel)

private theorem axis49297_true_false_208 : every (D49297.axisCheck axisDigits49297 true false) 208=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 192 16 axis49297_true_false_192 (by decide +kernel)

private theorem axis49297_true_false_224 : every (D49297.axisCheck axisDigits49297 true false) 224=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 208 16 axis49297_true_false_208 (by decide +kernel)

private theorem axis49297_true_false_240 : every (D49297.axisCheck axisDigits49297 true false) 240=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 224 16 axis49297_true_false_224 (by decide +kernel)

private theorem axis49297_true_false_256 : every (D49297.axisCheck axisDigits49297 true false) 256=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 240 16 axis49297_true_false_240 (by decide +kernel)

private theorem axis49297_true_false_272 : every (D49297.axisCheck axisDigits49297 true false) 272=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 256 16 axis49297_true_false_256 (by decide +kernel)

private theorem axis49297_true_false_288 : every (D49297.axisCheck axisDigits49297 true false) 288=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 272 16 axis49297_true_false_272 (by decide +kernel)

private theorem axis49297_true_false_304 : every (D49297.axisCheck axisDigits49297 true false) 304=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 288 16 axis49297_true_false_288 (by decide +kernel)

private theorem axis49297_true_false_320 : every (D49297.axisCheck axisDigits49297 true false) 320=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 304 16 axis49297_true_false_304 (by decide +kernel)

private theorem axis49297_true_false_336 : every (D49297.axisCheck axisDigits49297 true false) 336=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 320 16 axis49297_true_false_320 (by decide +kernel)

private theorem axis49297_true_false_352 : every (D49297.axisCheck axisDigits49297 true false) 352=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 336 16 axis49297_true_false_336 (by decide +kernel)

private theorem axis49297_true_false_368 : every (D49297.axisCheck axisDigits49297 true false) 368=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 352 16 axis49297_true_false_352 (by decide +kernel)

theorem axis49297_true_false : every (D49297.axisCheck axisDigits49297 true false) 384=true :=
  block_extend (D49297.axisCheck axisDigits49297 true false) 368 16 axis49297_true_false_368 (by decide +kernel)

#print axioms axis49297_true_false

private theorem axis49297_true_true_16 : every (D49297.axisCheck axisDigits49297 true true) 16=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 0 16 (by rfl) (by decide +kernel)

private theorem axis49297_true_true_32 : every (D49297.axisCheck axisDigits49297 true true) 32=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 16 16 axis49297_true_true_16 (by decide +kernel)

private theorem axis49297_true_true_48 : every (D49297.axisCheck axisDigits49297 true true) 48=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 32 16 axis49297_true_true_32 (by decide +kernel)

private theorem axis49297_true_true_64 : every (D49297.axisCheck axisDigits49297 true true) 64=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 48 16 axis49297_true_true_48 (by decide +kernel)

private theorem axis49297_true_true_80 : every (D49297.axisCheck axisDigits49297 true true) 80=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 64 16 axis49297_true_true_64 (by decide +kernel)

private theorem axis49297_true_true_96 : every (D49297.axisCheck axisDigits49297 true true) 96=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 80 16 axis49297_true_true_80 (by decide +kernel)

private theorem axis49297_true_true_112 : every (D49297.axisCheck axisDigits49297 true true) 112=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 96 16 axis49297_true_true_96 (by decide +kernel)

private theorem axis49297_true_true_128 : every (D49297.axisCheck axisDigits49297 true true) 128=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 112 16 axis49297_true_true_112 (by decide +kernel)

private theorem axis49297_true_true_144 : every (D49297.axisCheck axisDigits49297 true true) 144=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 128 16 axis49297_true_true_128 (by decide +kernel)

private theorem axis49297_true_true_160 : every (D49297.axisCheck axisDigits49297 true true) 160=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 144 16 axis49297_true_true_144 (by decide +kernel)

private theorem axis49297_true_true_176 : every (D49297.axisCheck axisDigits49297 true true) 176=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 160 16 axis49297_true_true_160 (by decide +kernel)

private theorem axis49297_true_true_192 : every (D49297.axisCheck axisDigits49297 true true) 192=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 176 16 axis49297_true_true_176 (by decide +kernel)

private theorem axis49297_true_true_208 : every (D49297.axisCheck axisDigits49297 true true) 208=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 192 16 axis49297_true_true_192 (by decide +kernel)

private theorem axis49297_true_true_224 : every (D49297.axisCheck axisDigits49297 true true) 224=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 208 16 axis49297_true_true_208 (by decide +kernel)

private theorem axis49297_true_true_240 : every (D49297.axisCheck axisDigits49297 true true) 240=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 224 16 axis49297_true_true_224 (by decide +kernel)

private theorem axis49297_true_true_256 : every (D49297.axisCheck axisDigits49297 true true) 256=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 240 16 axis49297_true_true_240 (by decide +kernel)

private theorem axis49297_true_true_272 : every (D49297.axisCheck axisDigits49297 true true) 272=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 256 16 axis49297_true_true_256 (by decide +kernel)

private theorem axis49297_true_true_288 : every (D49297.axisCheck axisDigits49297 true true) 288=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 272 16 axis49297_true_true_272 (by decide +kernel)

private theorem axis49297_true_true_304 : every (D49297.axisCheck axisDigits49297 true true) 304=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 288 16 axis49297_true_true_288 (by decide +kernel)

private theorem axis49297_true_true_320 : every (D49297.axisCheck axisDigits49297 true true) 320=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 304 16 axis49297_true_true_304 (by decide +kernel)

private theorem axis49297_true_true_336 : every (D49297.axisCheck axisDigits49297 true true) 336=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 320 16 axis49297_true_true_320 (by decide +kernel)

private theorem axis49297_true_true_352 : every (D49297.axisCheck axisDigits49297 true true) 352=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 336 16 axis49297_true_true_336 (by decide +kernel)

private theorem axis49297_true_true_368 : every (D49297.axisCheck axisDigits49297 true true) 368=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 352 16 axis49297_true_true_352 (by decide +kernel)

theorem axis49297_true_true : every (D49297.axisCheck axisDigits49297 true true) 384=true :=
  block_extend (D49297.axisCheck axisDigits49297 true true) 368 16 axis49297_true_true_368 (by decide +kernel)

#print axioms axis49297_true_true

theorem saturated49297 : D49297.Saturated axisDigits49297 where
  exponent_pos := by decide +kernel
  recover := ⟨2,5461,by decide +kernel⟩
  axes b r := by cases b <;> cases r; exacts [axis49297_false_false,axis49297_false_true,axis49297_true_false,axis49297_true_true]

#print axioms saturated49297

end OMA.SemiMagicCubes.Scale133Local.High
