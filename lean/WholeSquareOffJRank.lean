import WholeSquareOffJRankA
import WholeSquareOffJRankB
import WholeSquareOffJRankC

namespace OMA.SemiMagicCubes.OffJ

private theorem selected_eq_minor : selected = minor := by
  ext i j
  fin_cases i
  · exact selected_eq_minor_0 j
  · exact selected_eq_minor_1 j
  · exact selected_eq_minor_2 j
  · exact selected_eq_minor_3 j
  · exact selected_eq_minor_4 j
  · exact selected_eq_minor_5 j
  · exact selected_eq_minor_6 j
  · exact selected_eq_minor_7 j
  · exact selected_eq_minor_8 j
  · exact selected_eq_minor_9 j
  · exact selected_eq_minor_10 j
  · exact selected_eq_minor_11 j
  · exact selected_eq_minor_12 j
  · exact selected_eq_minor_13 j
  · exact selected_eq_minor_14 j
  · exact selected_eq_minor_15 j
  · exact selected_eq_minor_16 j
  · exact selected_eq_minor_17 j
  · exact selected_eq_minor_18 j
  · exact selected_eq_minor_19 j
  · exact selected_eq_minor_20 j
  · exact selected_eq_minor_21 j
  · exact selected_eq_minor_22 j
  · exact selected_eq_minor_23 j
  · exact selected_eq_minor_24 j
  · exact selected_eq_minor_25 j
  · exact selected_eq_minor_26 j
  · exact selected_eq_minor_27 j
  · exact selected_eq_minor_28 j
  · exact selected_eq_minor_29 j
  · exact selected_eq_minor_30 j
  · exact selected_eq_minor_31 j
  · exact selected_eq_minor_32 j
  · exact selected_eq_minor_33 j
  · exact selected_eq_minor_34 j

private theorem inverse_mul_minor : (leftInverse * minor) = (1 : Matrix (Fin 35) (Fin 35) F) := by
  ext i j
  fin_cases i
  · exact inverse_mul_minor_0 j
  · exact inverse_mul_minor_1 j
  · exact inverse_mul_minor_2 j
  · exact inverse_mul_minor_3 j
  · exact inverse_mul_minor_4 j
  · exact inverse_mul_minor_5 j
  · exact inverse_mul_minor_6 j
  · exact inverse_mul_minor_7 j
  · exact inverse_mul_minor_8 j
  · exact inverse_mul_minor_9 j
  · exact inverse_mul_minor_10 j
  · exact inverse_mul_minor_11 j
  · exact inverse_mul_minor_12 j
  · exact inverse_mul_minor_13 j
  · exact inverse_mul_minor_14 j
  · exact inverse_mul_minor_15 j
  · exact inverse_mul_minor_16 j
  · exact inverse_mul_minor_17 j
  · exact inverse_mul_minor_18 j
  · exact inverse_mul_minor_19 j
  · exact inverse_mul_minor_20 j
  · exact inverse_mul_minor_21 j
  · exact inverse_mul_minor_22 j
  · exact inverse_mul_minor_23 j
  · exact inverse_mul_minor_24 j
  · exact inverse_mul_minor_25 j
  · exact inverse_mul_minor_26 j
  · exact inverse_mul_minor_27 j
  · exact inverse_mul_minor_28 j
  · exact inverse_mul_minor_29 j
  · exact inverse_mul_minor_30 j
  · exact inverse_mul_minor_31 j
  · exact inverse_mul_minor_32 j
  · exact inverse_mul_minor_33 j
  · exact inverse_mul_minor_34 j

/-- The selected 35 rows already span the entire 35-dimensional coefficient space. -/
theorem macaulay_rank_35 (v : Fin 35 → F) :
    ∃ coefficients : Fin 35 → F, Matrix.vecMul coefficients selected = v := by
  refine ⟨Matrix.vecMul v leftInverse, ?_⟩
  rw [Matrix.vecMul_vecMul, selected_eq_minor, inverse_mul_minor, Matrix.vecMul_one]

#print axioms mons1_complete
#print axioms mons2_complete
#print axioms mons3_complete
#print axioms mons4_complete
#print axioms exponent_covers
#print axioms monomials_nodup
#print axioms pivot_rows_nodup
#print axioms macaulay_rank_35

end OMA.SemiMagicCubes.OffJ
