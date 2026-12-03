import ExclusiveDiagonalWeakTwoSupportRow
import ExclusiveDiagonalReduction

/-! Exact two-class criterion for the remaining global hypothesis of the diagonal sieve. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalImageCriterion

open RowLabelDenominators ExclusiveDiagonalMW ExclusiveDiagonalKummer
  ExclusiveDiagonalWeakTwoTranslation

theorem doubles_square (R : E.Point) : ∃ t : L, dval ((2:ℕ) • R)=t^2 := by
  obtain ⟨s,h⟩ := dval_hom R R
  refine ⟨s/dval R,?_⟩
  rw [two_nsmul,div_pow,eq_div_iff (pow_ne_zero _ (dval_ne R))]
  linear_combination h

theorem square_iff_double (P : E.Point) :
    (∃ t : L, dval P=t^2) ↔ ∃ R : E.Point, P=(2:ℕ) • R :=
  ⟨exact_two P,fun ⟨R,e⟩ => e ▸ doubles_square R⟩

def ImageBound : Prop := ∀ P : E.Point, (∃ t : L, dval P=t^2) ∨ ∃ t : L, dval P*dval G=t^2

/-- Only the parity of the coefficient of G is relevant in a weak two-descent. -/
theorem weak2_iff_image : Weak2 ↔ ImageBound := by
  refine ⟨?_,weak2_of_image⟩
  intro h P
  obtain ⟨n,R,eq⟩ := h P
  let S := (n/2) • G + R
  have split : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases split with even|odd
  · have de : P=(2:ℕ) • S := by
      calc P = (2*(n/2)) • G + (2:ℕ) • R := eq.trans (by rw [←even])
           _ = _ := by dsimp [S]; rw [mul_zsmul,two_zsmul,two_nsmul,two_nsmul]; abel
    exact .inl ((square_iff_double P).mpr ⟨S,de⟩)
  · have de : P=G+(2:ℕ) • S := by
      calc P = (2*(n/2)+1) • G + (2:ℕ) • R := eq.trans (by rw [←odd])
           _ = _ := by dsimp [S]; rw [add_zsmul,mul_zsmul,one_zsmul,two_zsmul,two_nsmul,two_nsmul]; abel
    obtain ⟨t,t2⟩ := doubles_square S
    have tn : t ≠ 0 := by
      intro z
      exact dval_ne _ (by rw [t2,z]; norm_num)
    obtain ⟨s,hs⟩ := dval_hom G ((2:ℕ) • S)
    rw [←de,t2] at hs
    right
    refine ⟨s/t,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ tn)]
    linear_combination hs

/-- All reduction maps in this application are kernel-checked at their good primes. -/
theorem row_not_781 (image : ImageBound) (r : Row) (hH : r.H=152551) (hK : r.K=8727992) :
    (r.differences.twist 0,r.differences.twist 1,r.differences.twist 2) ≠ (7,1,8) :=
  ExclusiveDiagonalWeakTwoSupportRow.row_not_781_of_image image
    ExclusiveDiagonalReduction.red11 ExclusiveDiagonalReduction.red17
    ExclusiveDiagonalReduction.red23 ExclusiveDiagonalReduction.red71 r hH hK

#print axioms doubles_square
#print axioms square_iff_double
#print axioms weak2_iff_image
#print axioms row_not_781

end OMA.SemiMagicCubes.ExclusiveDiagonalImageCriterion
