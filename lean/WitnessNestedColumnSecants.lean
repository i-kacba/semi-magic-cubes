import WitnessTransposedSecantsBelow
import WitnessTransposedSecantsClasses

/-! The two complete columns of the lower R35 control, in extreme-pair order. -/

namespace OMA.WitnessNestedColumnSecants

open OMA.WitnessRankTwo (Point)
open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow third value)
open OMA.WitnessTransposedSecants

def configuration : Rows :=
  ⟨below.a,belowExample.2,below.d,below.b,belowExample.1,below.e⟩

theorem aligned : Aligned configuration := by decide +kernel

theorem positive_offsets : 0<gap configuration ∧ 0<offset configuration := by
  decide +kernel

theorem new_cube_class (i : Fin 5) : cubeRat (gap configuration/gaps i)=false := by
  have h : (List.finRange 5).all (fun i => !cubeRat (gap configuration/gaps i))=true := by
    decide +kernel
  simpa using List.all_eq_true.mp h i (by simp)

theorem no_rescaling (i : Fin 5) (s : ℚ) : gap configuration≠s^3*gaps i := by
  intro h
  have hn := ne_of_gt (positive_gaps i)
  have eq : gap configuration/gaps i=s^3 := by rw [h]; field_simp
  have hc := new_cube_class i
  rw [eq,cubeRat_pow] at hc
  contradiction

theorem exact_first {p : Point} :
    p ∈ roundOne configuration ↔ p ∈ seeds configuration ∨
      ∃ a ∈ seeds configuration, ∃ b ∈ seeds configuration, third (1,1) a b=some p :=
  mem_first

theorem exact_second {p : Point} :
    p ∈ roundTwo configuration ↔ p ∈ roundOne configuration ∨
      ∃ a ∈ roundOne configuration, ∃ b ∈ roundOne configuration, third (1,1) a b=some p :=
  mem_final

def SameReducedDenominator : Prop :=
  ∀ p : Point, value (1,1) p=gap configuration → admissible configuration p → p.1.den=p.2.den

def unequalCount : ℕ :=
  ((roundTwo configuration).filter
    (fun p => decide (admissible configuration p ∧ p.1.den≠p.2.den))).length

end OMA.WitnessNestedColumnSecants

#print axioms OMA.WitnessNestedColumnSecants.aligned
#print axioms OMA.WitnessNestedColumnSecants.positive_offsets
#print axioms OMA.WitnessNestedColumnSecants.new_cube_class
#print axioms OMA.WitnessNestedColumnSecants.no_rescaling
#print axioms OMA.WitnessNestedColumnSecants.exact_first
#print axioms OMA.WitnessNestedColumnSecants.exact_second
