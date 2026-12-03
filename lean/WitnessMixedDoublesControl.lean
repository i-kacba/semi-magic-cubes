import WitnessMixedDoubles

/-! A genuine eight-cell extension outside the earlier one-chord roster. -/

namespace OMA.WitnessMixedDoubles.Control

open OMA.WitnessCubeClassJoin (Group Point points profiles cubeRat cubeRat_of_cube)
open OMA.WitnessAnchoredOrbit (flip)

def G : Group := (scope.find? (fun g => g.gap==170548651)).getD ⟨0,0,[]⟩
def P : Point := (555,74)
def Q : Point := (592,333)
def W : Point := (1533947924/2131343,1251069123/2131343)

theorem marked : P ∈ points G ∧ Q ∈ points G ∧
    (P,291) ∈ profiles G ∧ (Q,394) ∈ profiles G := by decide +kernel

theorem mixed_word : mix P Q false = some (flip W) := by decide +kernel

theorem new_point : W ∈ fresh G := by decide +kernel
theorem outside_previous : W ∉ previous G := (fresh_exact.mp new_point).2

def ninthValue : ℚ := W.2^3+291^3-74^3

theorem exact_missing : ninthValue=2192800200616978279472660696/9681887697839410607 := by
  decide +kernel

def eight : List ℚ := [74,555,291,333,592,394,W.2,W.1]

def values : Fin 3 → Fin 3 → ℚ :=
  ![![394^3,555^3,W.2^3],![74^3,ninthValue,592^3],![W.1^3,333^3,291^3]]

theorem eight_distinct : eight.Nodup ∧ eight.all (fun r => decide (0<r))=true := by
  decide +kernel

theorem sums : (∀ i, ∑ j, values i j = (∑ j, values 0 j)) ∧
    (∀ j, ∑ i, values i j = (∑ j, values 0 j)) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

theorem positive_noncube : (0:ℚ)<ninthValue ∧ ¬ ∃ t : ℚ, t^3=ninthValue := by
  refine ⟨by decide +kernel,?_⟩
  have e : cubeRat ninthValue=false := by decide +kernel
  rintro ⟨t,ht⟩
  rw [←ht,cubeRat_of_cube] at e
  exact Bool.noConfusion e

end OMA.WitnessMixedDoubles.Control

#print axioms OMA.WitnessMixedDoubles.Control.marked
#print axioms OMA.WitnessMixedDoubles.Control.mixed_word
#print axioms OMA.WitnessMixedDoubles.Control.new_point
#print axioms OMA.WitnessMixedDoubles.Control.outside_previous
#print axioms OMA.WitnessMixedDoubles.Control.exact_missing
#print axioms OMA.WitnessMixedDoubles.Control.eight_distinct
#print axioms OMA.WitnessMixedDoubles.Control.sums
#print axioms OMA.WitnessMixedDoubles.Control.positive_noncube
