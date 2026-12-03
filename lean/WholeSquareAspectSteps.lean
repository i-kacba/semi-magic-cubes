import WholeSquareTwoAgreementResidual

/-! The shorter axis forces a gain in the full product of root differences. -/
namespace OMA.SemiMagicCubes.WholeSquareAspectSteps

open ResearchClaims WholeSquareLineContentHeight WholeSquarePairContentHeight
open scoped BigOperators

abbrev span (g : Grid ℤ) := SixGaps.gap g 1
abbrev perp (g : Grid ℤ) := span (SixGaps.transpose g)
private def line (g : Grid ℤ) (j : Fin 3) := ∏ r, verticalStep g r j

private theorem step_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < verticalStep g r j :=
  sub_pos.mpr (hg.2.2.2.1 j (show (indexPair r).1 < (indexPair r).2 by fin_cases r <;> decide))

private theorem lines (g : Grid ℤ) : allRootSteps g = (line g 0*line g 1)*line g 2 := by
  have eq : allRootSteps g = ∏ r, ∏ l, verticalStep g r l := by
    symm
    exact Fin.prod_univ_three _
  rw [eq, Finset.prod_comm]
  exact Fin.prod_univ_three _

private theorem line_pos {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) : 0 < line g j :=
  Finset.prod_pos fun r _ => step_pos hg r j

private theorem line_lt {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    line g j < span g := by
  let d := g 2 j-g 0 j
  have dp : 0 < d := sub_pos.mpr (hg.2.2.2.1 j (by decide : (0:Fin 3)<2))
  have le (r : Fin 3) : verticalStep g r j ≤ d := sub_le_sub
    ((hg.2.2.2.1 j).monotone (show (indexPair r).2 ≤ 2 by omega))
    ((hg.2.2.2.1 j).monotone (show 0 ≤ (indexPair r).1 by omega))
  have upper : line g j ≤ ∏ _r : Fin 3, d :=
    Finset.prod_le_prod (fun r _ => (step_pos hg r j).le) (fun r _ => le r)
  have outer : d^3 < g 2 j^3-g 0 j^3 := by
    have a := mul_pos (mul_pos (hg.2.1 2 j) (hg.2.1 0 j)) dp
    dsimp [d] at *
    nlinarith only [a]
  change line g j < g 2 0^3-g 0 0^3
  have eq := AxialSearch.rectangle hg 0 2 j 0
  exact (by simpa using upper : line g j ≤ d^3).trans_lt (by linarith only [outer,eq])

private theorem far_line {g : Grid ℤ} (hg : SortedRootGrid g) :
    (perp g)^2 * line g 2 < ∏ r, SixGaps.gap g r := by
  let b := g 0 2
  have tpos := (ResidualGapProduct.gap_pos hg 1).2
  have small : perp g < b^3 := by
    change g 0 2^3-g 0 0^3 < g 0 2^3
    linarith only [pow_pos (hg.2.1 0 0) 3]
  have edge (r : Fin 3) : b^2 * verticalStep g r 2 < SixGaps.gap g r := by
    let i := (indexPair r).1
    let k := (indexPair r).2
    let x := g i 2
    let y := g k 2
    have step := step_pos hg r 2
    have eq : y^3-x^3=SixGaps.gap g r := by
      unfold SixGaps.gap
      linarith only [AxialSearch.rectangle hg i k 2 0]
    have hby : b ≤ y := (hg.2.2.2.1 2).monotone (by omega : (0:Fin 3) ≤ k)
    have inc : b^2 * verticalStep g r 2 ≤ y^2 * verticalStep g r 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg.2.1 0 2).le hby 2) step.le
    apply inc.trans_lt
    rw [← eq]
    change y^2*(y-x)<y^3-x^3
    have extra := mul_pos step (add_pos (mul_pos (hg.2.1 k 2) (hg.2.1 i 2)) (pow_pos (hg.2.1 i 2) 2))
    change 0 < (y-x)*(y*x+x^2) at extra
    nlinarith only [extra]
  calc
    (perp g)^2 * line g 2 < (b^3)^2 * line g 2 :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ small tpos.le (by decide)) (line_pos hg 2)
    _ = ∏ r, b^2 * verticalStep g r 2 := by rw [line, Fin.prod_univ_three, Fin.prod_univ_three]; ring
    _ < _ := Finset.prod_lt_prod_of_nonempty
      (fun r _ => mul_pos (pow_pos (hg.2.1 0 2) 2) (step_pos hg r 2))
      (fun r _ => edge r) Finset.univ_nonempty

private theorem axis_gain {g : Grid ℤ} (hg : SortedRootGrid g) :
    (perp g)^2 * allRootSteps g < (span g)^2 * ∏ r, SixGaps.gap g r := by
  have first := mul_lt_mul'' (line_lt hg 0) (line_lt hg 1) (line_pos hg 0).le (line_pos hg 1).le
  have far := far_line hg
  calc
    _ = (line g 0*line g 1)*((perp g)^2*line g 2) := by rw [lines]; ring
    _ < _ := by
      rw [pow_two (span g)]
      exact mul_lt_mul'' first far (mul_pos (line_pos hg 0) (line_pos hg 1)).le
        (mul_nonneg (sq_nonneg _) (line_pos hg 2).le)

private theorem axis_plain {g : Grid ℤ} (hg : SortedRootGrid g) :
    allRootSteps g < ∏ r, SixGaps.gap g r := by
  have eq : allRootSteps g = ∏ r, pairRootSteps g r := by
    symm
    exact Fin.prod_univ_three _
  rw [eq]
  exact Finset.prod_lt_prod_of_nonempty (fun r _ => by
    change 0 < ∏ j, verticalStep g r j
    exact Finset.prod_pos fun j _ => step_pos hg r j)
    (fun r _ => pair_lt_cube_gap hg r) Finset.univ_nonempty

theorem directional {g : Grid ℤ} (hg : SortedRootGrid g) :
    (perp g)^2 * rootSteps g < (span g)^2 * SixGaps.gapProduct g := by
  have ap : 0 < allRootSteps g := by
    rw [lines]
    exact mul_pos (mul_pos (line_pos hg 0) (line_pos hg 1)) (line_pos hg 2)
  have ht := AxialSearch.transpose_grid hg
  have tp : 0 < allRootSteps (SixGaps.transpose g) := by
    rw [lines]
    exact mul_pos (mul_pos (line_pos ht 0) (line_pos ht 1)) (line_pos ht 2)
  unfold rootSteps SixGaps.gapProduct
  rw [← mul_assoc, ← mul_assoc]
  exact mul_lt_mul'' (axis_gain hg) (axis_plain ht) (mul_nonneg (sq_nonneg _) ap.le) tp.le

theorem aspect_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    (max (span g) (perp g))^2 * rootSteps g <
      (min (span g) (perp g))^2 * SixGaps.gapProduct g := by
  rcases le_total (span g) (perp g) with h | h
  · simpa only [max_eq_right h,min_eq_left h] using directional hg
  · rw [max_eq_left h,min_eq_right h]
    have t := directional (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg)
    have js : rootSteps (SixGaps.transpose g) = rootSteps g := mul_comm _ _
    have ds : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
    rwa [js, ds] at t

#print axioms directional
#print axioms aspect_steps

end OMA.SemiMagicCubes.WholeSquareAspectSteps
