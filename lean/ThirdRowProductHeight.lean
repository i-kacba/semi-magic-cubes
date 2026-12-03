import ThirdRowProductSieve
import ThirdRowProductCertificate

/-! Scale-133 denominator bound from all seven diagonal classes. -/

namespace OMA.SemiMagicCubes.ThirdRowProduct

open RowLabelDenominators ThirdRowDenominator

theorem candidate_counts : (candidates 464).length=42 ∧ (candidates 1000).length=98 := by
  decide +kernel

theorem product_lower (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    (lo : ∀ i, 1 < r.rootDen i) : 100000000 < r.rootDen 0*r.rootDen 1*r.rootDen 2 := by
  let pass : ℕ × ℕ × ℕ → Bool := fun (a,b,c) => clearClass a b c
  have checked : ExclusiveDiagonalSignature.seven.all pass = true := by
    unfold ExclusiveDiagonalSignature.seven
    exact clear_seven
  apply product_of_check r hH hK lo
  exact (List.all_eq_true (l := ExclusiveDiagonalSignature.seven) (p := pass)).mp checked
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2)
    (ExclusiveDiagonalSignatureRow.row_seven r hH hK)

theorem third_base_height {T : ℚ} (h : Compatible T) (h₁ : T≠13824/133)
    (h₂ : T≠1520875/3591) : ∃ w : ℕ, T.den=133*w^3 ∧ 1900000000 < w := by
  obtain ⟨r,hH,hK,_,den,fr,_⟩ := ThirdRowExclusivePatterns.third_row_patterns h h₁ h₂
  have lo (i : Fin 4) : 1 < r.rootDen i := by
    have pos := r.rootDen_pos i
    by_contra! hsmall
    have one : r.rootDen i=1 := by omega
    apply fr i
    rw [r.label_den,one,one_pow]
  have split := ExclusiveDiagonalSieveRow.rootDen_mod r 3
  have ne7 := ThirdRowSevenLabel.rootDen_ne_seven r hH hK 3
  have ne13 : r.rootDen 3≠13 := fun eq =>
    FourthLabelCubic.excluded r hH hK (p:=13) (by decide) (eq ▸ dvd_refl _)
  have lower := lo 3
  have nineteen : 19 ≤ r.rootDen 3 := by omega
  have product := Nat.le_of_dvd r.hw r.product_dvd
  rw [Fin.prod_univ_four] at product
  refine ⟨r.w,den,?_⟩
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (product_lower r hH hK lo)
    (by decide : 0 < 19)) ((Nat.mul_le_mul_left _ nineteen).trans product)

#print axioms candidate_counts
#print axioms product_lower
#print axioms third_base_height

end OMA.SemiMagicCubes.ThirdRowProduct
