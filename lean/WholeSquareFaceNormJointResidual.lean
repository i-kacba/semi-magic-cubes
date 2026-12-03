import WholeSquareFaceNormJoint
import WholeSquareGapRemainder

/-! Compare the cancellation from the nine face norm minors with the
actual cofactor after all previously credited factors. -/
namespace OMA.SemiMagicCubes.WholeSquareFaceNormJoint

open ResearchClaims WholeSquareFaceNormCofactor WholeSquareCubicSlopeDet
open WholeSquareMixedVandermonde WholeSquareTwoAgreementResidual

open scoped BigOperators
open WholeSquareGapRemainder (remainder)

private theorem remainder_dvd {A B t : ℤ} (ap : 0 < A) :
    remainder A B ∣ t ↔ A ∣ B*t := by
  constructor
  · intro h
    have d := mul_dvd_mul (Int.gcd_dvd_right A B) h
    rwa [mul_comm (Int.gcd A B : ℤ) (remainder A B), WholeSquareGapRemainder.remainder,
      Int.ediv_mul_cancel (Int.gcd_dvd_left A B)] at d
  · exact WholeSquareGapRemainder.complementary_dvd ap

private theorem remainder_pos {A B : ℤ} (ap : 0 < A) : 0 < remainder A B := by
  have gp : 0 ≤ (Int.gcd A B : ℤ) := by positivity
  have e : remainder A B * (Int.gcd A B : ℤ) = A := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (e.symm ▸ ap : 0 < remainder A B * (Int.gcd A B : ℤ)) gp

/-- After division of the pivot, the same cancellation holds for every
multiplier. This includes all six gaps and every prime depth. -/
theorem joint_dvd_iff {g : Grid ℤ} (hg : SortedRootGrid g) (t : ℤ) :
    SixGaps.gapProduct g ∣ (Matrix.of g).det*t ↔
      normCommon g ∣ minorCommon g*t := by
  rw [←mul_dvd_mul_iff_left (minorCommon_pos hg).ne',
    mul_comm (minorCommon g) (SixGaps.gapProduct g), ←gap_joint hg]
  rw [show minorCommon g*((Matrix.of g).det*t)=
    (Matrix.of g).det*(minorCommon g*t) by ring]
  exact mul_dvd_mul_iff_left (RootDeterminant.det_pos_int hg).ne'

private theorem remainder_ext {A B C D : ℤ} (ap : 0 < A) (cp : 0 < C)
    (h : ∀ t : ℤ, remainder A B ∣ t ↔ remainder C D ∣ t) : remainder A B = remainder C D :=
  le_antisymm (Int.le_of_dvd (remainder_pos (B:=D) cp) ((h _).mpr (dvd_refl _)))
    (Int.le_of_dvd (remainder_pos (B:=B) ap) ((h _).mp (dvd_refl _)))

/-- The shared cancellation by the minor gcd alone recovers exactly the
previous root determinant credit. -/
theorem determinant_credit_exact {g : Grid ℤ} (hg : SortedRootGrid g) :
    remainder (normCommon g) (minorCommon g) =
      remainder (SixGaps.gapProduct g) (Matrix.of g).det := by
  apply remainder_ext (normCommon_pos hg) (ResidualGapProduct.gapProduct_pos hg)
  intro t
  rw [remainder_dvd (normCommon_pos hg), remainder_dvd (ResidualGapProduct.gapProduct_pos hg)]
  exact (joint_dvd_iff hg t).symm

noncomputable def previous (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  WholeSquareMixedMinor.minor g *
    (WholeSquarePairContentHeight.incidenceProduct g * WholeSquareRectangleContent.budget g *
      DeterminantCredit.credit S g)

theorem cofactor_dvd_iff {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) (t : ℤ) :
    cofactor g S ∣ t ↔ remainder (normCommon g) (minorCommon g*previous g S) ∣ t := by
  have p := ResidualGapProduct.gapProduct_pos hg
  change remainder (residual g) (multiplier g S) ∣ t ↔ _
  rw [remainder_dvd (residual_pos hg), remainder_dvd (normCommon_pos hg)]
  change remainder (SixGaps.gapProduct g) (WholeSquareMixedMinor.minor g) ∣ multiplier g S*t ↔ _
  rw [remainder_dvd p]
  rw [show WholeSquareMixedMinor.minor g*(multiplier g S*t)=
    (Matrix.of g).det*(previous g S*t) by unfold multiplier previous; ring, mul_assoc (minorCommon g) (previous g S) t]
  exact joint_dvd_iff hg (previous g S*t)

/-- The uncovered factor is the fully reduced joint norm content. No
support assumption or prime subdivision is needed in this identity. -/
theorem cofactor_exact {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    cofactor g S = remainder (normCommon g) (minorCommon g*previous g S) := by
  apply remainder_ext (residual_pos hg) (normCommon_pos hg)
  exact cofactor_dvd_iff hg S

theorem weighted_dvd_delta_sq {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    weighted g i j ∣ (SixGaps.gapProduct g)^2 := by
  have one (r s : Fin 3) : faceNorm g r s ∣ vertical g r * horizontal g s := by
    refine ⟨-cof g r s,?_⟩
    linear_combination cof_norm hg r s
  have four : normBlock g i j ∣ (gapBlock g i j)^2 := by
    let a := vertical g (next i)
    let b := vertical g (prev i)
    let c := horizontal g (next j)
    let d := horizontal g (prev j)
    have e : normBlock g i j ∣ (a*c)*(a*d)*(b*c)*(b*d) :=
      mul_dvd_mul (mul_dvd_mul
        (mul_dvd_mul (one (next i) (next j)) (one (next i) (prev j))) (one (prev i) (next j)))
        (one (prev i) (prev j))
    rwa [show (a*c)*(a*d)*(b*c)*(b*d) = (gapBlock g i j)^2 by
      change (a*c)*(a*d)*(b*c)*(b*d) = (a*b*c*d)^2
      ring] at e
  rw [←omitted_times_gapBlock g i j]
  exact (mul_dvd_mul (dvd_refl _) four).trans ⟨omitted g i j,by ring⟩

theorem common_dvd_delta_sq {g : Grid ℤ} (hg : SortedRootGrid g) :
    normCommon g ∣ (SixGaps.gapProduct g)^2 :=
  (common_dvd (weighted g) 0 0).trans (weighted_dvd_delta_sq hg 0 0)

/-- Each gap occurs three times among the omitted factors and each face
occurs in four complementary blocks. -/
theorem weighted_product (g : Grid ℤ) :
    (∏ i, ∏ j, weighted g i j) =
      (SixGaps.gapProduct g)^3*(∏ i, ∏ j, faceNorm g i j)^4 := by
  rw [←omitted_times_gapBlock g 0 0]
  simp only [Fin.prod_univ_three, weighted, omitted, normBlock, gapBlock,
    next_zero, next_one, next_two, prev_zero, prev_one, prev_two]
  ring

theorem normCommon_ninth_dvd (g : Grid ℤ) :
    (normCommon g)^9 ∣ (SixGaps.gapProduct g)^3*(∏ i, ∏ j, faceNorm g i j)^4 := by
  have p : (∏ _i : Fin 3, ∏ _j : Fin 3, normCommon g) ∣ (∏ i, ∏ j, weighted g i j) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    apply Finset.prod_dvd_prod_of_dvd
    intro j _
    exact common_dvd (weighted g) i j
  simpa only [weighted_product, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ←pow_mul,
    show 3*3=9 by decide] using p

/-- The gap and norm product budget, with the full cancellation against
the credited factors retained. -/
theorem cofactor_ninth_budget {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    (cofactor g S)^9*(Int.gcd (normCommon g) (minorCommon g*previous g S) : ℤ)^9 ≤
      (SixGaps.gapProduct g)^3*(∏ i, ∏ j, faceNorm g i j)^4 := by
  have hp (i j : Fin 3) : 0 < faceNorm g i j := by
    have d : 0 < diag g i j := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
    have a : 0 < anti g i j := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
    unfold faceNorm WholeSquareUncreditedGapNorm.quad
    positivity
  have product : 0 < ∏ i, ∏ j, faceNorm g i j :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hp i j
  have e : cofactor g S*(Int.gcd (normCommon g) (minorCommon g*previous g S) : ℤ) =
      normCommon g := by
    rw [cofactor_exact hg S]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  rw [←mul_pow,e]
  exact Int.le_of_dvd
    (mul_pos (pow_pos (ResidualGapProduct.gapProduct_pos hg) 3) (pow_pos product 4))
    (normCommon_ninth_dvd g)

/-- A sufficient inequality on the common cancellation, in terms of the
actual norm products of all nine faces. -/
theorem cutoff_of_cancellation {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {C : ℤ} (cp : 0 ≤ C)
    (bound : (SixGaps.gapProduct g)^3*(∏ i, ∏ j, faceNorm g i j)^4 ≤
      ((C*(g 2 2)^3)*(Int.gcd (normCommon g) (minorCommon g*previous g S) : ℤ))^9) :
    (g 2 2)^7 < C^27 := by
  let J : ℤ := Int.gcd (normCommon g) (minorCommon g*previous g S)
  have jp : 0 < J := by
    dsimp [J]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (normCommon_pos hg).ne'
  apply WholeSquareCubicCofactor.height_cutoff hg hs cp
  refine le_of_mul_le_mul_right ?_ jp
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg cp (pow_nonneg (hg.2.1 2 2).le 3)) jp.le)
  rw [mul_pow]
  exact (cofactor_ninth_budget hg S).trans bound

#print axioms WholeSquareGapRemainder.complementary_dvd
#print axioms WholeSquareCubicCofactor.height_cutoff
#print axioms joint_dvd_iff
#print axioms determinant_credit_exact
#print axioms cofactor_dvd_iff
#print axioms cofactor_exact
#print axioms weighted_dvd_delta_sq
#print axioms common_dvd_delta_sq
#print axioms weighted_product
#print axioms normCommon_ninth_dvd
#print axioms cofactor_ninth_budget
#print axioms cutoff_of_cancellation

end OMA.SemiMagicCubes.WholeSquareFaceNormJoint
