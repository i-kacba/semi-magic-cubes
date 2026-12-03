import FourthLabelCubic
import ThirdRowOnePart97

/-! Lower bound for the denominator of a third compatible base at scale 133. -/

namespace OMA.SemiMagicCubes.FourthLabelCubic

open RowLabelDenominators ThirdRowDenominator

theorem height (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992)
    (lo : ∀ i, 1 < r.rootDen i) : 27090751 ≤ r.w := by
  have split := ExclusiveDiagonalSieveRow.rootDen_mod r 3
  have lower := lo 3
  have ne7 := ThirdRowSevenLabel.rootDen_ne_seven r hH hK 3
  have nd := excluded r hH hK (p := 13) (by decide)
  have ne13 : r.rootDen 3 ≠ 13 := fun h => nd (h ▸ dvd_refl _)
  have nineteen : 19 ≤ r.rootDen 3 := by omega
  have w := Nat.le_of_dvd r.hw r.product_dvd
  rw [Fin.prod_univ_four] at w
  exact le_trans (Nat.mul_le_mul (ThirdRowOnePart.three_product_lower r hH hK lo) nineteen) w

theorem third_base_height {T : ℚ} (h : Compatible T)
    (h₁ : T ≠ 13824/133) (h₂ : T ≠ 1520875/3591) :
    ∃ w : ℕ, T.den = 133*w^3 ∧ 27090751 ≤ w := by
  obtain ⟨r,hH,hK,_,hd,fr,_⟩ := ThirdRowExclusivePatterns.third_row_patterns h h₁ h₂
  refine ⟨r.w,hd,height r hH hK fun i => ?_⟩
  have pos := r.rootDen_pos i
  by_contra! hsmall
  have one : r.rootDen i = 1 := by omega
  apply fr i
  rw [r.label_den,one,one_pow]

#print axioms height
#print axioms third_base_height

end OMA.SemiMagicCubes.FourthLabelCubic
