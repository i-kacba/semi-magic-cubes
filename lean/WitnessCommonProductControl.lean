import WitnessCommonProductCertified

/-! One positive physical probe for the locally admissible interior shape. -/

namespace OMA.WitnessCommonProduct.Control

open OMA.WitnessCubeClassJoin (Point cubeRat)

def f₁ : Point := cubed (14329251/384234031,2/15)
def f₂ : Point := cubed (1/10,389010439/3458106279)
def s : Interior := fromFactors f₁ f₂
def t : ℚ := 29042561405701212847027988480/29083939933829806871958270087

theorem four_interior :
    geometry s=true ∧ [1-s.L,1-s.M,1-s.N,1-s.P].all cubeRat=true := by
  decide +kernel

theorem exact_probe :
    t ∈ probes s ∧ radicands s t=[41378528128594024930281607/29083939933829806871958270087,26479695079248415202259/518643647654029477826416339,13301728447967055746598847/14016680215106762957059840000,2942188342138712800251/3630508475766548483497714624] := by
  decide +kernel

theorem only_one_axis :
    (radicands s t).all (fun r => decide (0 < r))=true ∧
    ((radicands s t).filter cubeRat).length=1 ∧
    ¬ ∀ z ∈ radicands s t, ∃ r : ℚ, 0 < r ∧ r^3=z :=
  ⟨by decide +kernel,by decide +kernel,failure_sound (by decide +kernel)⟩

end OMA.WitnessCommonProduct.Control

#print axioms OMA.WitnessCommonProduct.Control.four_interior
#print axioms OMA.WitnessCommonProduct.Control.exact_probe
#print axioms OMA.WitnessCommonProduct.Control.only_one_axis
