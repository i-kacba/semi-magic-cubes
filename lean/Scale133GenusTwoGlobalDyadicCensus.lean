import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.SemiMagicCubes.Scale133Global.Dyadic

abbrev down8 : ZMod 1024 →+* ZMod 8 := ZMod.castHom (by decide) _

abbrev sqMask : ℕ := 0x202021202020212020202120203021202020212020202120202021202030212020202120202021202020212020302120202021202020213020202120203021202020212020202120202021202030212020202120202021202020212020302130202021202020212020202120203021202020212020202130202021202030213

set_option maxRecDepth 8192 in
theorem square_mask : ∀ y : ZMod 1024, sqMask.testBit (y^2).val=true := by decide +kernel

set_option maxRecDepth 8192 in
theorem residue_mask : ∀ x : ZMod 1024,
    sqMask.testBit (x^3+(3*x-540)^2).val=true → down8 x=0 ∨ down8 x=3 ∨ down8 x=7 := by decide +kernel

#print axioms down8
#print axioms sqMask
#print axioms square_mask
#print axioms residue_mask

end OMA.SemiMagicCubes.Scale133Global.Dyadic
