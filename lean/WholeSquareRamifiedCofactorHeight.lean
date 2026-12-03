import WholeSquareRamifiedCofactorBudget

/-! The aspect-sensitive height lower bound after removing the full ramified part. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedCofactor

open ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedResidualHeight
open WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorBudget WholeSquareDoubleLineCofactorAspect
open WholeSquarePairContentHeight WholeSquareLineContentHeight WholeSquareRectangleContent
open WholeSquareOuterSpanFloor

theorem aspect_lower_split {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (2:ℤ)^12*(SixGaps.gapProduct g)^4*(maxSpan g)^18 <
      ((3:ℤ)^9*splitCofactor g S)^18*(minSpan g)^18 := by
  let Δ := SixGaps.gapProduct g
  let M := maxSpan g
  let m := minSpan g
  let D := (Matrix.of g).det
  let I := incidenceProduct g
  let B := budget g
  let P := DeterminantCredit.credit S g
  let J := inertPart g S
  let U := ramifiedPart g S
  let X := I*B*P*J*U
  let G : ℤ := Int.gcd (residual g) (multiplier g S)
  let A := G*J*U
  let Q := splitCofactor g S
  let C : ℤ := 3^9
  have cpos : 0 < C := by decide
  have mp : 0 < m := minSpan_pos hg
  have Mp : 0 < M := mp.trans_le (minSpan_le_maxSpan g)
  have dp : 0 < D := RootDeterminant.det_pos_int hg
  have ip0 (f : Grid ℤ) (hf : SortedRootGrid f) : 0 < ∏ r, pairContent f r :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun p hp =>
      pow_pos (by exact_mod_cast ((mem_pairPrimes hf _ _ p).mp hp).1.pos) _
  have ip : 0 < I := mul_pos (ip0 g hg) (ip0 _ (AxialSearch.transpose_grid hg))
  have bp : 0 < B := by
    unfold B budget blockProduct
    exact Finset.prod_pos fun q _ => Finset.prod_pos fun p hp =>
      pow_pos (by exact_mod_cast ((mem_blockPrimes hg q p).mp hp).1.pos) _
  have pp : 0 < P := Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (hs p hp).1.pos) _
  have jp : 0 < J := by
    change 0 < ∏ p ∈ (cofactor g S).natAbs.primeFactors.filter (fun p => p % 3=2),
      (p : ℤ)^padicValInt p (cofactor g S)
    exact Finset.prod_pos fun p h => pow_pos
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos) _
  have up : 0 < U := pow_pos (by decide : (0:ℤ)<3) _
  have xp : 0 < X := mul_pos (mul_pos (mul_pos (mul_pos ip bp) pp) jp) up
  have rp : 0 < C^2*rootSteps g := mul_pos (pow_pos cpos 2) (steps_pos hg)
  have scale : C^2 = (3:ℤ)^18 := by decide
  have xs : X^2 ≤ C^2*rootSteps g := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) rp.le
    have i7 : I^4 ≤ I^7 := pow_le_pow_right₀ (by omega) (by decide)
    calc
      (X^2)^2 = (((P^4*(I^4*B^4))*J^4)*U^4) := by dsimp [X]; ring
      _ ≤ (((P^4*(I^7*B^4))*J^4)*U^4) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i7 (by positivity)) (by positivity))
          (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [scale]
        exact Int.le_of_dvd (pow_pos (scale ▸ rp) 2) (joint_steps_after_three hg prim hs)
  have shape : (X*M)^2 < C^2*(Δ*m^2) := by
    have e := WholeSquareAspectSteps.aspect_steps hg
    change M^2*rootSteps g < m^2*Δ at e
    calc
      _ = M^2*X^2 := by ring
      _ ≤ M^2*(C^2*rootSteps g) := mul_le_mul_of_nonneg_left xs (sq_nonneg _)
      _ = C^2*(M^2*rootSteps g) := by ring
      _ < C^2*(m^2*Δ) := mul_lt_mul_of_pos_left e (pow_pos cpos 2)
      _ = _ := by ring
  have gp : 0 < G := by
    dsimp [G]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (multiplier g S) (residual_pos hg).ne'
  have ap : 0 < A := mul_pos (mul_pos gp jp) up
  have qp : 0 < Q := split_pos hg S
  have ale : A ≤ D*X := by
    apply Int.le_of_dvd (mul_pos dp xp)
    have gg : G ∣ multiplier g S := Int.gcd_dvd_right _ _
    simpa only [A, X, multiplier, D, I, B, P, mul_assoc] using
      mul_dvd_mul (mul_dvd_mul gg (dvd_refl J)) (dvd_refl U)
  have eq : Q*A = residual g := by
    calc
      _ = ((Q*U)*J)*G := by dsimp [A]; ring
      _ = cofactor g S * G := by
        rw [show Q*U=afterInert g S from split_factor g S, show afterInert g S*J=cofactor g S from
          after_inert_factor g S]
      _ = _ := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have six : (A*M)^6 < C^6*(Δ^4*m^6) := calc
    _ ≤ (D*(X*M))^6 := pow_le_pow_left₀ (mul_pos ap Mp).le (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ale Mp.le) 6
    _ = D^6*((X*M)^2)^3 := by ring
    _ < Δ*(C^2*(Δ*m^2))^3 := mul_lt_mul'' (WholeSquareUniformGap.det_sixth_lt_product hg)
      (pow_lt_pow_left₀ shape (sq_nonneg _) (by decide)) (pow_nonneg dp.le 6) (by positivity)
    _ = _ := by ring
  have h18 : (A*M)^18 < C^18*(Δ^12*m^18) := by
    simpa only [mul_pow,← pow_mul] using
      pow_lt_pow_left₀ six (pow_nonneg (mul_pos ap Mp).le 6) (by decide : 3 ≠ 0)
  have lo := pow_lt_pow_left₀ (residual_ninth hg) (by positivity) (by decide : 2 ≠ 0)
  rw [← eq] at lo
  apply lt_of_mul_lt_mul_right (a := Δ^12) _ (pow_nonneg (ResidualGapProduct.gapProduct_pos hg).le 12)
  calc
    ((2:ℤ)^12*Δ^4*M^18)*Δ^12 = (64*Δ^8)^2*M^18 := by ring
    _ < ((Q*A)^9)^2*M^18 := mul_lt_mul_of_pos_right lo (pow_pos Mp 18)
    _ = Q^18*(A*M)^18 := by ring
    _ < Q^18*(C^18*(Δ^12*m^18)) := mul_lt_mul_of_pos_left h18 (pow_pos qp 18)
    _ = _ := by change _ = (C*Q)^18*m^18*Δ^12; ring

/-- An upper bound for the split-only cofactor at cubic order would give
the same height cutoff exponent with an absolute ramified constant. -/
theorem height_lower_split {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (g 2 2)^88 < (3:ℤ)^243*(splitCofactor g S)^27 := by
  let Q := splitCofactor g S
  have qp : 0 < (3:ℤ)^9*Q := mul_pos (by decide) (split_pos hg S)
  have h := WholeSquareOuterSpanFloor.height_lower hg qp (aspect_lower_split hg prim hs).le
  have e : (g 2 2)^88 < ((3:ℤ)^9*Q)^27 := by
    apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg qp.le 27)
    simpa only [← pow_mul] using h
  simpa only [mul_pow,← pow_mul] using e

#print axioms aspect_lower_split
#print axioms height_lower_split

end OMA.SemiMagicCubes.WholeSquareRamifiedCofactor
