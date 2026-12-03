import WholeSquareJointRectangleResidual
import WholeSquareDoubleLineCofactorAspect

/-! Effective cutoffs corresponding to the two proposed uniform upper bounds. -/
namespace OMA.SemiMagicCubes.WholeSquareResidualCutoffs

open ResearchClaims WholeSquareMixedResidualHeight WholeSquareJointRectangleResidual
open WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorAspect

theorem rectangle_gap_ninth {g : Grid ℤ} (hg : SortedRootGrid g) :
    1024 * (minGap g)^12 < (rectangleFree g)^9 := by
  apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg (rectangleFree_pos hg).le 9)
  calc
    (1024 * (minGap g)^12)^2 = (2 : ℤ)^20 * (minGap g)^24 := by ring
    _ < (rectangleFree g)^18 := gap_lower hg
    _ = ((rectangleFree g)^9)^2 := by ring

theorem rectangle_gap_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : (rectangleFree g)^9 ≤ C * (minGap g)^11) : 1024 * minGap g < C := by
  apply lt_of_mul_lt_mul_right (a := (minGap g)^11) _ (pow_nonneg (minGap_pos hg).le 11)
  calc
    (1024 * minGap g) * (minGap g)^11 = 1024 * (minGap g)^12 := by ring
    _ < _ := (rectangle_gap_ninth hg).trans_le cap

theorem after_inert_cubic_cutoff {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {C : ℤ}
    (cap : afterInert g S ≤ C * (g 2 2)^3) : (g 2 2)^7 < C^27 := by
  have qp : 0 < afterInert g S := by
    have low := height_lower_after_inert hg prim hs
    have z := hg.2.1 2 2
    exact (Odd.strictMono_pow (R := ℤ) (by decide : Odd 27)).lt_iff_lt.mp
      (by simpa using (pow_pos z 88).trans low : (0 : ℤ)^27 < (afterInert g S)^27)
  apply lt_of_mul_lt_mul_right (a := (g 2 2)^81) _ (pow_nonneg (hg.2.1 2 2).le 81)
  calc
    (g 2 2)^7 * (g 2 2)^81 = (g 2 2)^88 := by ring
    _ < (afterInert g S)^27 := height_lower_after_inert hg prim hs
    _ ≤ (C * (g 2 2)^3)^27 := pow_le_pow_left₀ qp.le cap 27
    _ = C^27 * (g 2 2)^81 := by ring

/-- A bound of order Z^(13/4) is already below the threshold 88/27. -/
theorem after_inert_quartic_cutoff {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {C : ℤ}
    (cap : (afterInert g S)^4 ≤ C * (g 2 2)^13) : g 2 2 < C^27 := by
  let Z := g 2 2
  let Q := afterInert g S
  have zp : 0 < Z := hg.2.1 2 2
  have low : Z^88 < Q^27 := height_lower_after_inert hg prim hs
  have up : Q^4 ≤ C * Z^13 := cap
  apply lt_of_mul_lt_mul_right (a := Z^351) _ (pow_nonneg zp.le 351)
  calc
    Z * Z^351 = (Z^88)^4 := by ring
    _ < (Q^27)^4 := pow_lt_pow_left₀ low (pow_nonneg zp.le 88) (by decide)
    _ = (Q^4)^27 := by ring
    _ ≤ (C * Z^13)^27 := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 27)).monotone up
    _ = C^27 * Z^351 := by ring

#print axioms after_inert_quartic_cutoff
#print axioms rectangle_gap_ninth
#print axioms rectangle_gap_cutoff
#print axioms after_inert_cubic_cutoff

end OMA.SemiMagicCubes.WholeSquareResidualCutoffs
