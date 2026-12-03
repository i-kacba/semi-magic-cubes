import WitnessFixedColumnTranslate

/-! Complete two-round census and two eight-cell examples outside the known rows. -/

namespace OMA.WitnessFixedColumnTranslate

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (positive value cubeRat)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem census :
    roundOne.length=12 ∧ roundTwo.length=40 ∧
      (roundTwo.filter (fun p => decide (positive p))).length=11 ∧
      (roundTwo.filter (fun p => decide (positive p) && nonintegral p)).length=9 ∧
      (roundTwo.filter (fun p => decide (eight p))).length=9 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lifts_exact : lifts=[(225,188),(298,279)] := by
  decide +kernel

theorem lift_values :
    forced (225,188)=(2241:ℚ)^3 ∧ forced (298,279)=(2242:ℚ)^3 := by
  decide +kernel

theorem no_complete_roundTwo {p : Point} (hp : p ∈ roundTwo) (he : eight p) :
    ¬ ∃ r : ℚ, r^3=forced p := by
  rintro ⟨r,hr⟩
  have hl := mem_lift hp he.1 hr
  rw [lifts_exact] at hl
  simp at hl
  rcases hl with rfl | rfl
  · exact (show ¬ eight (225,188) by decide +kernel) he
  · exact (show ¬ eight (298,279) by decide +kernel) he

def below : Point := (3077/18,1133/18)
def above : Point := (1657882/2269,1651131/2269)

def Control (p : Point) : Prop :=
  p ∈ roundTwo ∧ eight p ∧ nonintegral p=true ∧ 0<forced p ∧ cubeRat (forced p)=false

instance (p : Point) : Decidable (Control p) := by
  unfold Control
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem below_checked : Control below ∧ below.2<188 ∧ forced below=65598850587005/5832 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem above_checked : Control above ∧ 279<above.2 ∧
    forced above=135894472983290834632/11681631109 := by
  decide +kernel

theorem control_facts {p : Point} (hp : Control p) :
    (∀ i, ∑ j, square p i j=total p) ∧ (∀ j, ∑ i, square p i j=total p) ∧
      (¬ ∃ r : ℚ, r^3=forced p) := by
  obtain ⟨hrow,hcol⟩ := six_sums (on_gap hp.1)
  exact ⟨hrow,hcol,forced_non_cube hp.2.2.2.2⟩

theorem bracket_false : ¬ Bracket := by
  intro h
  exact (not_le_of_gt below_checked.2.1)
    (h below (on_gap below_checked.1.1) below_checked.1.2.1).1

end OMA.WitnessFixedColumnTranslate

#print axioms OMA.WitnessFixedColumnTranslate.census
#print axioms OMA.WitnessFixedColumnTranslate.lifts_exact
#print axioms OMA.WitnessFixedColumnTranslate.lift_values
#print axioms OMA.WitnessFixedColumnTranslate.no_complete_roundTwo
#print axioms OMA.WitnessFixedColumnTranslate.below_checked
#print axioms OMA.WitnessFixedColumnTranslate.above_checked
#print axioms OMA.WitnessFixedColumnTranslate.control_facts
#print axioms OMA.WitnessFixedColumnTranslate.bracket_false
