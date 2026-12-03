import WitnessTransposedSecants

/-! Cube classes of the five gaps and the sign of each new forced offset. -/

namespace OMA.WitnessTransposedSecants

open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow)

theorem positive_gaps : ∀ i, 0<gaps i := by
  have h : (List.finRange 5).all (fun i => decide (0<gaps i))=true := by decide +kernel
  exact fun i => of_decide_eq_true (List.all_eq_true.mp h i (by simp))

theorem pair_cube_classes : ∀ i j, i<j → cubeRat (gaps j/gaps i)=false := by
  have h : (List.finRange 5).all (fun i =>
      (List.finRange 5).all (fun j => if i<j then !cubeRat (gaps j/gaps i) else true))=true := by
    decide +kernel
  intro i j hij
  have hi := List.all_eq_true.mp h i (by simp)
  have hj := List.all_eq_true.mp hi j (by simp)
  simpa [hij] using hj

theorem no_common_scale {i j : Fin 5} (hij : i<j) (s : ℚ) :
    gaps j ≠ s^3*gaps i := by
  intro h
  have hi := ne_of_gt (positive_gaps i)
  have eq : gaps j/gaps i=s^3 := by rw [h]; field_simp
  have hc := pair_cube_classes i j hij
  rw [eq,cubeRat_pow] at hc
  contradiction

theorem offset_signs :
    0<offset pair02 ∧ offset pair12<0 ∧ 0<offset below ∧ 0<offset above := by
  decide +kernel

end OMA.WitnessTransposedSecants

#print axioms OMA.WitnessTransposedSecants.positive_gaps
#print axioms OMA.WitnessTransposedSecants.pair_cube_classes
#print axioms OMA.WitnessTransposedSecants.no_common_scale
#print axioms OMA.WitnessTransposedSecants.offset_signs
