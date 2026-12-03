import WitnessEightCubeCertificate

/-! The two eight-cube seeds for the rational roster expansion. -/

namespace OMA.WitnessRationalSupport

open OMA.WitnessEightCubeCertificate (not_rat_cube_of_zmod)

def lineSums (g : Fin 3 → Fin 3 → ℤ) (total : ℤ) : Prop :=
  (∀ i, ∑ j, g i j = total) ∧ ∀ j, ∑ i, g i j = total

def marked (roots : List ℤ) : Prop := roots.Nodup ∧ ∀ r ∈ roots, 0 < r

theorem rankTwo_control :
    lineSums ![![72^3,678^3,619^3], ![178^3,618^3,675^3], ![543202659,115^3,165^3]] 549215659 ∧
      marked [72,678,619,178,618,675,115,165] ∧ ¬ ∃ r : ℚ, (543202659 : ℚ) = r^3 := by
  refine ⟨?_, ?_, not_rat_cube_of_zmod (p := 31) (M := 543202659) (by decide +kernel)⟩
  · unfold lineSums
    decide +kernel
  · unfold marked
    decide +kernel

theorem boyer_control :
    lineSums ![![235788435,72^3,178^3], ![115^3,162^3,618^3], ![165^3,619^3,51^3]] 241801435 ∧
      marked [72,178,115,162,618,165,619,51] ∧ ¬ ∃ r : ℚ, (235788435 : ℚ) = r^3 := by
  refine ⟨?_, ?_, not_rat_cube_of_zmod (p := 31) (M := 235788435) (by decide +kernel)⟩
  · unfold lineSums
    decide +kernel
  · unfold marked
    decide +kernel

end OMA.WitnessRationalSupport

#print axioms OMA.WitnessRationalSupport.rankTwo_control
#print axioms OMA.WitnessRationalSupport.boyer_control
