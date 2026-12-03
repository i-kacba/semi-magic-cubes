import WitnessNestedColumnSecants

/-! Complete two-round census and an unequal-denominator control. -/

namespace OMA.WitnessNestedColumnSecants

open OMA.WitnessRankTwo (Point)
open OMA.WitnessTransposedSecants

theorem exact_constants :
    gap configuration=4412854220771784184178870989/10465002937649548224 ∧
      offset configuration=4745953 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem census :
    metrics configuration=[12,40,15,15,13,13] ∧ unequalCount=7 ∧ lifts configuration=[] := by
  decide +kernel

theorem no_complete_roundTwo {p : Point} (hp : p ∈ roundTwo configuration)
    (ha : admissible configuration p) : ¬ ∃ r : ℚ, r^3=forced configuration p :=
  no_completion census.2.2 hp ha

def examplePair : Point :=
  (853571458730011759261895693665299908773/1036868067525906223160139009505786716,
   4390252918599339747845478580281247/8532629466629686327623389205762)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem example_checked :
    examplePair ∈ roundTwo configuration ∧ admissible configuration examplePair ∧
      examplePair.1.den=1036868067525906223160139009505786716 ∧
      examplePair.2.den=8532629466629686327623389205762 ∧
      forced configuration examplePair=
        87567445513916484266277581521663343796789076786813025495962503304597922969423330451011822360005740007/
        621224621025353035447191511780766552917102173972840799565949883207518606418942931939236510728 := by
  decide +kernel

theorem example_sums :
    (∀ i, ∑ j, square configuration examplePair i j=total configuration examplePair) ∧
      (∀ j, ∑ i, square configuration examplePair i j=total configuration examplePair) :=
  six_sums aligned (on_gap aligned example_checked.1)

theorem example_noncube : ¬ ∃ r : ℚ, r^3=forced configuration examplePair :=
  no_complete_roundTwo example_checked.1 example_checked.2.1

theorem same_reduced_denominator_false : ¬ SameReducedDenominator := by
  intro h
  have he := h examplePair (on_gap aligned example_checked.1) example_checked.2.1
  rw [example_checked.2.2.1,example_checked.2.2.2.1] at he
  norm_num at he

end OMA.WitnessNestedColumnSecants

#print axioms OMA.WitnessNestedColumnSecants.exact_constants
#print axioms OMA.WitnessNestedColumnSecants.census
#print axioms OMA.WitnessNestedColumnSecants.no_complete_roundTwo
#print axioms OMA.WitnessNestedColumnSecants.example_checked
#print axioms OMA.WitnessNestedColumnSecants.example_sums
#print axioms OMA.WitnessNestedColumnSecants.example_noncube
#print axioms OMA.WitnessNestedColumnSecants.same_reduced_denominator_false
