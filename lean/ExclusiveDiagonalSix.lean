import ExclusiveDiagonalHeightRow
import ExclusiveDiagonalImageCriterion
import ExclusiveDiagonalTwoIdealNonsquare
import ExclusiveDiagonalSignatureRow

/-! The two square classes on the Mordell curve and the six remaining row twists. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalSix

open RowLabelDenominators ExclusiveDiagonalMW ExclusiveDiagonalKummer
  ExclusiveDiagonalWeakTwoTranslation ExclusiveDiagonalImageCriterion

theorem weak2 : Weak2 :=
  (weak_of_finiteIndex ExclusiveDiagonalHeightRow.finiteIndex
    ExclusiveDiagonalReduction.red5 ExclusiveDiagonalReduction.red17).1

theorem image_bound : ImageBound := weak2_iff_image.mp weak2

/-- Every point belongs to precisely one of the classes of the identity and G. -/
theorem image_classes (P : E.Point) :
    (∃ s : L, dval P=s^2) ↔ ¬ ∃ t : L, dval P*dval G=t^2 := by
  constructor
  · rintro ⟨s,hs⟩ ⟨t,ht⟩
    have sn : s ≠ 0 := by
      intro z
      exact dval_ne P (by rw [hs,z]; norm_num)
    apply ExclusiveDiagonalTwoIdealNonsquare.dval_G_not_sq
    refine ⟨t/s, ?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero 2 sn),←hs,mul_comm]
    exact ht
  · exact (image_bound P).resolve_right

def six : List (ℕ × ℕ × ℕ) :=
  [(1,151,26), (1,7,8), (31,151,182), (37,1,38), (4921,1,8), (1147,64477,65624)]

theorem row_six (r : Row) (hH : r.H=152551) (hK : r.K=8727992) :
    (r.differences.twist 0,r.differences.twist 1,r.differences.twist 2) ∈ six := by
  have hs := ExclusiveDiagonalSignatureRow.row_seven r hH hK
  have hn := ExclusiveDiagonalHeightRow.row_not_781 r hH hK
  simpa only [ExclusiveDiagonalSignature.seven,six,List.mem_cons,List.not_mem_nil,
    hn,false_or] using hs

#print axioms weak2
#print axioms image_bound
#print axioms image_classes
#print axioms row_six

end OMA.SemiMagicCubes.ExclusiveDiagonalSix
