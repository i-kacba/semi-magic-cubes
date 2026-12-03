import Scale133GenusTwo8192P16927Data
import Scale133GenusTwo8192Saturation

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private def axisDigits16927_0 : Blocks := (.fork (.fork (.fork (.leaf 0xd090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b0000) (.leaf 0x0)) (.fork (.leaf 0x0) (.leaf 0))) (.fork (.fork (.leaf 0xd090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b00000d090a02070b0000) (.leaf 0)) (.fork (.leaf 0x0) (.leaf 0))))
private def axisDigits16927 : Blocks := axisDigits16927_0

private theorem axis16927_false_false_16 : every (D16927.axisCheck axisDigits16927 false false) 16=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 0 16 (by rfl) (by decide +kernel)

private theorem axis16927_false_false_32 : every (D16927.axisCheck axisDigits16927 false false) 32=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 16 16 axis16927_false_false_16 (by decide +kernel)

private theorem axis16927_false_false_48 : every (D16927.axisCheck axisDigits16927 false false) 48=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 32 16 axis16927_false_false_32 (by decide +kernel)

private theorem axis16927_false_false_64 : every (D16927.axisCheck axisDigits16927 false false) 64=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 48 16 axis16927_false_false_48 (by decide +kernel)

private theorem axis16927_false_false_80 : every (D16927.axisCheck axisDigits16927 false false) 80=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 64 16 axis16927_false_false_64 (by decide +kernel)

private theorem axis16927_false_false_96 : every (D16927.axisCheck axisDigits16927 false false) 96=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 80 16 axis16927_false_false_80 (by decide +kernel)

private theorem axis16927_false_false_112 : every (D16927.axisCheck axisDigits16927 false false) 112=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 96 16 axis16927_false_false_96 (by decide +kernel)

theorem axis16927_false_false : every (D16927.axisCheck axisDigits16927 false false) 128=true :=
  block_extend (D16927.axisCheck axisDigits16927 false false) 112 16 axis16927_false_false_112 (by decide +kernel)

#print axioms axis16927_false_false

private theorem axis16927_false_true_16 : every (D16927.axisCheck axisDigits16927 false true) 16=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 0 16 (by rfl) (by decide +kernel)

private theorem axis16927_false_true_32 : every (D16927.axisCheck axisDigits16927 false true) 32=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 16 16 axis16927_false_true_16 (by decide +kernel)

private theorem axis16927_false_true_48 : every (D16927.axisCheck axisDigits16927 false true) 48=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 32 16 axis16927_false_true_32 (by decide +kernel)

private theorem axis16927_false_true_64 : every (D16927.axisCheck axisDigits16927 false true) 64=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 48 16 axis16927_false_true_48 (by decide +kernel)

private theorem axis16927_false_true_80 : every (D16927.axisCheck axisDigits16927 false true) 80=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 64 16 axis16927_false_true_64 (by decide +kernel)

private theorem axis16927_false_true_96 : every (D16927.axisCheck axisDigits16927 false true) 96=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 80 16 axis16927_false_true_80 (by decide +kernel)

private theorem axis16927_false_true_112 : every (D16927.axisCheck axisDigits16927 false true) 112=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 96 16 axis16927_false_true_96 (by decide +kernel)

theorem axis16927_false_true : every (D16927.axisCheck axisDigits16927 false true) 128=true :=
  block_extend (D16927.axisCheck axisDigits16927 false true) 112 16 axis16927_false_true_112 (by decide +kernel)

#print axioms axis16927_false_true

private theorem axis16927_true_false_16 : every (D16927.axisCheck axisDigits16927 true false) 16=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 0 16 (by rfl) (by decide +kernel)

private theorem axis16927_true_false_32 : every (D16927.axisCheck axisDigits16927 true false) 32=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 16 16 axis16927_true_false_16 (by decide +kernel)

private theorem axis16927_true_false_48 : every (D16927.axisCheck axisDigits16927 true false) 48=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 32 16 axis16927_true_false_32 (by decide +kernel)

private theorem axis16927_true_false_64 : every (D16927.axisCheck axisDigits16927 true false) 64=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 48 16 axis16927_true_false_48 (by decide +kernel)

private theorem axis16927_true_false_80 : every (D16927.axisCheck axisDigits16927 true false) 80=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 64 16 axis16927_true_false_64 (by decide +kernel)

private theorem axis16927_true_false_96 : every (D16927.axisCheck axisDigits16927 true false) 96=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 80 16 axis16927_true_false_80 (by decide +kernel)

private theorem axis16927_true_false_112 : every (D16927.axisCheck axisDigits16927 true false) 112=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 96 16 axis16927_true_false_96 (by decide +kernel)

private theorem axis16927_true_false_128 : every (D16927.axisCheck axisDigits16927 true false) 128=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 112 16 axis16927_true_false_112 (by decide +kernel)

theorem axis16927_true_false : every (D16927.axisCheck axisDigits16927 true false) 132=true :=
  block_extend (D16927.axisCheck axisDigits16927 true false) 128 4 axis16927_true_false_128 (by decide +kernel)

#print axioms axis16927_true_false

private theorem axis16927_true_true_16 : every (D16927.axisCheck axisDigits16927 true true) 16=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 0 16 (by rfl) (by decide +kernel)

private theorem axis16927_true_true_32 : every (D16927.axisCheck axisDigits16927 true true) 32=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 16 16 axis16927_true_true_16 (by decide +kernel)

private theorem axis16927_true_true_48 : every (D16927.axisCheck axisDigits16927 true true) 48=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 32 16 axis16927_true_true_32 (by decide +kernel)

private theorem axis16927_true_true_64 : every (D16927.axisCheck axisDigits16927 true true) 64=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 48 16 axis16927_true_true_48 (by decide +kernel)

private theorem axis16927_true_true_80 : every (D16927.axisCheck axisDigits16927 true true) 80=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 64 16 axis16927_true_true_64 (by decide +kernel)

private theorem axis16927_true_true_96 : every (D16927.axisCheck axisDigits16927 true true) 96=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 80 16 axis16927_true_true_80 (by decide +kernel)

private theorem axis16927_true_true_112 : every (D16927.axisCheck axisDigits16927 true true) 112=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 96 16 axis16927_true_true_96 (by decide +kernel)

private theorem axis16927_true_true_128 : every (D16927.axisCheck axisDigits16927 true true) 128=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 112 16 axis16927_true_true_112 (by decide +kernel)

theorem axis16927_true_true : every (D16927.axisCheck axisDigits16927 true true) 132=true :=
  block_extend (D16927.axisCheck axisDigits16927 true true) 128 4 axis16927_true_true_128 (by decide +kernel)

#print axioms axis16927_true_true

theorem saturated16927 : D16927.Saturated axisDigits16927 where
  exponent_pos := by decide +kernel
  recover := ⟨2,31,by decide +kernel⟩
  axes b r := by cases b <;> cases r; exacts [axis16927_false_false,axis16927_false_true,axis16927_true_false,axis16927_true_true]

#print axioms saturated16927

end OMA.SemiMagicCubes.Scale133Local.High
