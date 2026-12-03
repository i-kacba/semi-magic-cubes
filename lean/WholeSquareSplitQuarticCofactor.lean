import WholeSquareQuarticCofactor
import WholeSquareRamifiedCofactorBudget

/-! Quartic lower bounds and exact fixed-center cancellation for the split cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitQuarticCofactor

open ResearchClaims WholeSquareMixedMinor WholeSquareTwoAgreementResidual
open WholeSquareDoubleLineCofactorAspect WholeSquareDoubleLineCofactorBudget
open WholeSquarePairContentHeight WholeSquareRectangleContent WholeSquareRamifiedCofactor
open WholeSquareQuarticCofactor (armProduct gap_budget determinant_bound)
open WholeSquareGapRemainder (remainder)
open scoped BigOperators

theorem step_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (SixGaps.gapProduct g)^2 ≤ ((3:ℤ)^9*splitCofactor g S)^2 *
      (minor g*(Matrix.of g).det)^2*rootSteps g := by
  let Δ := SixGaps.gapProduct g
  let K := minor g
  let D := (Matrix.of g).det
  let G : ℤ := Int.gcd Δ (K*multiplier g S)
  let P := DeterminantCredit.credit S g
  let I := incidenceProduct g
  let B := budget g
  let J := inertPart g S
  let U := ramifiedPart g S
  let X := I*B*P*J*U
  let Q := splitCofactor g S
  let H := (3:ℤ)^18*rootSteps g
  have hp : 0<H := mul_pos (by decide) (steps_pos hg)
  have kd : 0<K*D := mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)
  have x4 : X^4∣H^2 := by
    have i : I^4∣I^7 := pow_dvd_pow _ (by decide)
    calc
      X^4 = (P^4*(I^4*B^4))*J^4*U^4 := by dsimp [X]; ring
      _ ∣ previousBudget g S*U^4 :=
        mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _)
          (mul_dvd_mul i (dvd_refl _))) (dvd_refl _)) (dvd_refl _)
      _ ∣ H^2 := joint_steps_after_three hg prim hs
  have a : G*J*U∣(K*D)*X := by
    have gd : G∣K*multiplier g S := Int.gcd_dvd_right _ _
    have h := mul_dvd_mul (mul_dvd_mul gd (dvd_refl J)) (dvd_refl U)
    have e : (K*multiplier g S)*J*U=(K*D)*X := by dsimp [multiplier,X,D,I,B,P]; ring
    rwa [e] at h
  have a4 : (G*J*U)^4∣(K*D)^4*H^2 := by
    have h := pow_dvd_pow_of_dvd a 4
    rw [mul_pow (K*D) X] at h
    exact h.trans (mul_dvd_mul (dvd_refl _) x4)
  have a2 : (G*J*U)^2≤(K*D)^2*H := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (sq_nonneg _) hp.le)
    calc
      ((G*J*U)^2)^2 = (G*J*U)^4 := by ring
      _ ≤ (K*D)^4*H^2 := Int.le_of_dvd (mul_pos (pow_pos kd 4) (pow_pos hp 2)) a4
      _ = ((K*D)^2*H)^2 := by ring
  have e : Q*(G*J*U)=Δ := calc
    _ = ((Q*U)*J)*G := by ring
    _ = cofactor g S*G := by rw [show Q*U=afterInert g S from split_factor g S,
      show afterInert g S*J=cofactor g S from after_inert_factor g S]
    _ = _ := WholeSquareDeterminantLattices.gap_factor hg S
  change Δ^2≤((3:ℤ)^9*Q)^2*(K*D)^2*rootSteps g
  rw [← e,mul_pow]
  calc
    _ ≤ Q^2*((K*D)^2*H) := mul_le_mul_of_nonneg_left a2 (sq_nonneg _)
    _ = _ := by dsimp only [H]; ring

theorem weighted_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    armProduct g*g 2 2^4 < ((3:ℤ)^9*splitCofactor g S)*(minor g*(Matrix.of g).det) := by
  have qp : 0<(3:ℤ)^9*splitCofactor g S := mul_pos (by decide) (split_pos hg S)
  have kd := mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)
  have w := (gap_budget hg).trans_le (step_budget hg prim hs)
  apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg qp.le kd.le)
  rw [mul_pow ((3:ℤ)^9*splitCofactor g S) (minor g*(Matrix.of g).det)]
  exact lt_of_mul_lt_mul_right (by simpa only [mul_comm (rootSteps g)] using w :
    _*rootSteps g<_*rootSteps g) (steps_pos hg).le

theorem quartic_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    4*(g 2 2)^4 < (3:ℤ)^9*splitCofactor g S := by
  let A := armProduct g
  let T := minor g*(Matrix.of g).det
  let Q := (3:ℤ)^9*splitCofactor g S
  have ap : 0<A := mul_pos (mul_pos (hg.2.1 1 1) (pow_pos (hg.2.1 1 2) 2))
    (pow_pos (hg.2.1 2 1) 2)
  have h : A*g 2 2^4<Q*T := weighted_height hg prim hs
  have u : 4*T<A := determinant_bound hg
  have eu := mul_lt_mul_of_pos_left u (show 0<Q from mul_pos (by decide) (split_pos hg S))
  apply lt_of_mul_lt_mul_left (a:=A) _ ap.le
  nlinarith only [h,eu]

theorem cubic_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {C : ℤ} (upper : splitCofactor g S≤C*g 2 2^3) :
    4*g 2 2<(3:ℤ)^9*C := by
  have h := (quartic_floor hg prim hs).trans_le
    (mul_le_mul_of_nonneg_left upper (by decide : (0:ℤ)≤3^9))
  apply lt_of_mul_lt_mul_right (a:=(g 2 2)^3) _ (pow_nonneg (hg.2.1 2 2).le 3)
  nlinarith only [h]

theorem cubic_remainder {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {C V : ℤ} (vp : 0<V) (size : V≤C*g 2 2^3) :
    4*g 2 2<(3:ℤ)^9*C*remainder (splitCofactor g S) V := by
  let Q := splitCofactor g S
  let G : ℤ := Int.gcd Q V
  let R := remainder Q V
  have eqn : R*G=Q := Int.ediv_mul_cancel (Int.gcd_dvd_left Q V)
  have qp : 0<Q := split_pos hg S
  have gn : 0≤G := Int.natCast_nonneg _
  have rp : 0<R := pos_of_mul_pos_left (eqn.symm ▸ qp) gn
  have gv : G≤V := Int.le_of_dvd vp (Int.gcd_dvd_right Q V)
  rw [mul_assoc]
  apply cubic_cutoff hg prim hs
  calc
    Q = R*G := eqn.symm
    _ ≤ R*(C*g 2 2^3) := mul_le_mul_of_nonneg_left (gv.trans size) rp.le
    _ = _ := by ring

#print axioms step_budget
#print axioms weighted_height
#print axioms quartic_floor
#print axioms cubic_cutoff
#print axioms cubic_remainder

end OMA.SemiMagicCubes.WholeSquareSplitQuarticCofactor
