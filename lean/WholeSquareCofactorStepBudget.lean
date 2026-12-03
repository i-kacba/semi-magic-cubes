import WholeSquareDoubleLineCofactorAspect
import WholeSquareDeterminantLattices

/-! Retain the joint integer root-step budget in the after-inert cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorStepBudget

open ResearchClaims WholeSquareMixedMinor WholeSquareTwoAgreementResidual
open WholeSquareDoubleLineCofactorAspect WholeSquareDoubleLineCofactorBudget
open WholeSquarePairContentHeight WholeSquareLineContentHeight
open scoped BigOperators

theorem step_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (SixGaps.gapProduct g)^2 ≤ (afterInert g S)^2 *
      (WholeSquareMixedMinor.minor g * (Matrix.of g).det)^2 *
      WholeSquarePairContentHeight.rootSteps g := by
  let E := afterInert g S
  let K := minor g
  let D := (Matrix.of g).det
  let I := incidenceProduct g
  let B := WholeSquareRectangleContent.budget g
  let P := DeterminantCredit.credit S g
  let J := inertPart g S
  let G : ℤ := Int.gcd (SixGaps.gapProduct g) (K * multiplier g S)
  let X := I*B*P*J
  have pf (f : Grid ℤ) (hf : SortedRootGrid f) : 0 < allRootSteps f := by
    have d {i k : Fin 3} (ik : i<k) : 0 < rootStepProduct f i k :=
      Finset.prod_pos fun j _ => sub_pos.mpr (hf.2.2.2.1 j ik)
    exact mul_pos (mul_pos (d (by decide)) (d (by decide))) (d (by decide))
  have rp : 0 < rootSteps g := mul_pos (pf g hg) (pf _ (AxialSearch.transpose_grid hg))
  have kp : 0 < K*D := mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)
  have x4 : X^4 ∣ (rootSteps g)^2 := by
    have d : I^4 ∣ I^7 := pow_dvd_pow _ (by decide)
    calc
      X^4 = (P^4*(I^4*B^4))*J^4 := by dsimp [X]; ring
      _ ∣ (P^4*(I^7*B^4))*J^4 :=
        mul_dvd_mul (mul_dvd_mul (dvd_refl _) (mul_dvd_mul d (dvd_refl _))) (dvd_refl _)
      _ ∣ _ := cofactor_joint_steps hg prim hs
  have gx : G*J ∣ (K*D)*X := by
    have gd : G ∣ K*multiplier g S := Int.gcd_dvd_right _ _
    have h := mul_dvd_mul gd (dvd_refl J)
    have e : (K*multiplier g S)*J=(K*D)*X := by dsimp [multiplier,D,I,B,P,X]; ring
    rwa [e] at h
  have h4 : (G*J)^4 ∣ (K*D)^4*(rootSteps g)^2 := by
    have h := pow_dvd_pow_of_dvd gx 4
    rw [mul_pow (K*D) X] at h
    exact h.trans (mul_dvd_mul (dvd_refl _) x4)
  have h2 : (G*J)^2 ≤ (K*D)^2*rootSteps g := by
    have h := Int.le_of_dvd (mul_pos (pow_pos kp 4) (pow_pos rp 2)) h4
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (sq_nonneg _) rp.le)
    calc
      ((G*J)^2)^2 = (G*J)^4 := by ring
      _ ≤ (K*D)^4*(rootSteps g)^2 := h
      _ = ((K*D)^2*rootSteps g)^2 := by ring
  have eq : E*(G*J)=SixGaps.gapProduct g := by
    calc
      _ = (E*J)*G := by ring
      _ = cofactor g S*G := by rw [show E*J=cofactor g S from after_inert_factor g S]
      _ = _ := WholeSquareDeterminantLattices.gap_factor hg S
  rw [←eq,mul_pow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2 (sq_nonneg E)

#print axioms step_budget

end OMA.SemiMagicCubes.WholeSquareCofactorStepBudget
