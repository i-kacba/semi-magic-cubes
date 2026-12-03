import WholeSquareRectangleContentBudget
import WholeSquareInertRectangleLoss

/-! Apply the joint height bound to the actual mixed-minor residual. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleContent

open ResearchClaims WholeSquareMixedVandermonde
open WholeSquarePairContentHeight (incidenceProduct)
open WholeSquareMixedResidualHeight (minGap)
open WholeSquareInertRectangleLoss (relabel)

private def blockOrder (i : Fin 3) : Equiv.Perm (Fin 3) :=
  ![(Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2), Equiv.swap 1 2, Equiv.refl _] i

private theorem blockOrder_spec : ∀ i : Fin 3,
    blockOrder i 0 = (indexPair (blockPair i)).1 ∧
      blockOrder i 1 = (indexPair (blockPair i)).2 ∧ blockOrder i 2 = i := by decide

private theorem blockOrder_ne : ∀ (i : Fin 3) (j : Fin 2), blockOrder i j.castSucc ≠ i := by decide

theorem residual_cap {g : Grid ℤ} (hg : SortedRootGrid g) (q : Fin 3 × Fin 3) (p : ℕ)
    (hp : p ∈ blockPrimes g q) :
    padicValInt p (residual g) ≤ exponent g q p := by
  obtain ⟨prime, inert, block⟩ := (mem_blockPrimes hg q p).mp hp
  let _ : Fact p.Prime := ⟨prime⟩
  let f := relabel g (blockOrder q.1) (blockOrder q.2)
  have fne (i j : Fin 3) : f i j ≠ 0 := (hg.2.1 _ _).ne'
  have rows := blockOrder_spec q.1
  have cols := blockOrder_spec q.2
  have h : WholeSquareInertRectangleLoss.Block p f := by
    refine ⟨fun i j => block.inside _ _ (blockOrder_ne _ _) (blockOrder_ne _ _), ?_, ?_⟩
    · intro i
      change ¬ (p : ℤ) ∣ g (blockOrder q.1 i.castSucc) (blockOrder q.2 2)
      rw [cols.2.2]
      exact block.outsideCol _ (blockOrder_ne _ _)
    · intro j
      change ¬ (p : ℤ) ∣ g (blockOrder q.1 2) (blockOrder q.2 j.castSucc)
      rw [rows.2.2]
      exact block.outsideRow _ (blockOrder_ne _ _)
  have bound := WholeSquareInertRectangleLoss.residual_valuation_bound hg inert h
  change padicValInt p (residual g) ≤
    2 * WholeSquareInertRectangleLoss.diagonalDepth p f +
      (WholeSquareInertRectangleLoss.leastDepth p f - WholeSquareInertRectangleLoss.oppositeDepth p f) at bound
  rw [WholeSquareInertRectangleLoss.diagonalDepth, padicValInt.mul (fne 0 0) (fne 1 1),
    padicValInt.mul (fne 0 1) (fne 1 0)] at bound
  simpa only [exponent, diagonalDepth, blockDepth, NonunitGapDeterminant.rootVal,
    WholeSquareInertRectangleLoss.leastDepth, WholeSquareInertRectangleLoss.oppositeDepth,
    f, relabel, rows.1, rows.2.1, rows.2.2, cols.1, cols.2.1, cols.2.2] using bound

theorem residual_rectanglePart_dvd_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    rectanglePart g (residual g) ∣ budget g :=
  rectanglePart_dvd_budget g (residual g) (residual_cap hg)

theorem residual_rectangle_height {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℤ}
    (hL : 0 ≤ L) (hle : L ≤ incidenceProduct g) :
    L^42 * (rectanglePart g (residual g))^24 < (minGap g)^143 :=
  conditional_height hg hL hle (residual_cap hg)

theorem residual_rectangle_delta {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℤ}
    (hL : 1 ≤ L) (hle : L ≤ incidenceProduct g) :
    (L * rectanglePart g (residual g))^2 < SixGaps.gapProduct g :=
  conditional_delta hg hL hle (residual_cap hg)

#print axioms residual_cap
#print axioms residual_rectanglePart_dvd_budget
#print axioms residual_rectangle_height
#print axioms residual_rectangle_delta

end OMA.SemiMagicCubes.WholeSquareRectangleContent
