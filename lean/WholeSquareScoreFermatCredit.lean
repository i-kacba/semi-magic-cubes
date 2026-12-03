import WholeSquareScoreFermatDefects
import WholeSquareScoreDerivativeGcd

/-! Fourth-power divisibility of the product of the nine nonzero defects. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreFermatCredit

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareScoreFermatDefects

theorem fourth_credit {g : Grid ℤ} (hg : g∈candidates) :
    let d := evenScores g; let e := oddScores g
    (Int.gcd (product (edges d)) (product (edges e)):ℤ)^4 ∣
      (SixGaps.gapProduct g)^3*(product d)^3*∏ i, ∏ j, defect d e i j := by
  let d := evenScores g
  let e := oddScores g
  have h := WholeSquareScoreDerivativeGcd.fourth_dvd
    (fun i j => mixed d e i j * defect d e i j) (edges d) (edges e) (incident_dvd hg)
  change (Int.gcd (product (edges d)) (product (edges e)):ℤ)^4 ∣
    ∏ i, ∏ j, (mixed d e i j * defect d e i j) at h
  simp_rw [Finset.prod_mul_distrib] at h
  have result := mixed_product hg
  change (∏ i, ∏ j, mixed d e i j)= -(SixGaps.gapProduct g)^3*(product d)^3 at result
  rw [result] at h
  simpa only [neg_mul, dvd_neg] using h

/-- On a score tie the same divisibility contains the entire other
Vandermonde, since the tied side's Vandermonde is zero. -/
theorem tied_credit {g : Grid ℤ} (hg : g∈candidates) (tie : WholeSquareTieTorus.Tied g) :
    let d := evenScores g; let e := oddScores g
    (product (edges d)+product (edges e))^4 ∣
      (SixGaps.gapProduct g)^3*(product d)^3*∏ i, ∏ j, defect d e i j := by
  have h := fourth_credit hg
  dsimp only at h ⊢
  have ab (t : ℤ) : |t|^4=t^4 := by
    rcases le_total 0 t with s|s
    · rw [abs_of_nonneg s]
    · rw [abs_of_nonpos s]; ring
  rcases tie with same | same
  · have zero : product (edges (evenScores g))=0 := by
      dsimp [product,edges,evenScores]
      simp [same]
    simpa [zero,Int.natCast_natAbs,ab] using h
  · have zero : product (edges (oddScores g))=0 := by
      dsimp [product,edges,oddScores]
      simp [same]
    simpa [zero,Int.natCast_natAbs,ab] using h

#print axioms fourth_credit
#print axioms tied_credit
end OMA.SemiMagicCubes.WholeSquareScoreFermatCredit
