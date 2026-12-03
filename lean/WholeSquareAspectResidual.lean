import WholeSquareAspectSteps

/-! Retain the ratio of the two outer axial spans in the lower bound for the
cofactor of the mixed determinant. -/
namespace OMA.SemiMagicCubes.WholeSquareAspectResidual

open ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedResidualHeight
open WholeSquarePairContentHeight WholeSquareLineContentHeight WholeSquareRectangleContent
open WholeSquareTwoAgreements WholeSquareTwoAgreementResidual WholeSquareAspectSteps
open scoped BigOperators

private theorem size_algebra {Δ D X M m A E R : ℤ}
    (dp : 0 < Δ) (detp : 0 < D) (xp : 0 < X) (mp : 0 < m) (Mp : 0 < M)
    (ap : 0 < A) (ep : 0 < E) (ale : A ≤ D*X) (eq : E*A = R)
    (low : 64*Δ^8 < R^9) (det : D^6 < Δ) (shape : (X*M)^2 < Δ*m^2) :
    (2:ℤ)^12*Δ^4*M^18 < E^18*m^18 := by
  have six : (A*M)^6 < Δ^4*m^6 := calc
    _ ≤ (D*(X*M))^6 := pow_le_pow_left₀ (mul_pos ap Mp).le (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ale Mp.le) 6
    _ = D^6*((X*M)^2)^3 := by ring
    _ < Δ*(Δ*m^2)^3 := mul_lt_mul'' det
      (pow_lt_pow_left₀ shape (sq_nonneg _) (by decide)) (pow_nonneg detp.le 6) (by positivity)
    _ = _ := by ring
  have p := pow_lt_pow_left₀ six (pow_nonneg (mul_pos ap Mp).le 6) (by decide : 3 ≠ 0)
  have h18 : (A*M)^18 < Δ^12*m^18 := by
    simpa only [mul_pow,← pow_mul] using p
  have lo := pow_lt_pow_left₀ low (by positivity) (by decide : 2 ≠ 0)
  rw [← eq] at lo
  apply lt_of_mul_lt_mul_right (a := Δ^12) _ (pow_nonneg dp.le 12)
  calc
    ((2:ℤ)^12*Δ^4*M^18)*Δ^12 = (64*Δ^8)^2*M^18 := by ring
    _ < ((E*A)^9)^2*M^18 := mul_lt_mul_of_pos_right lo (pow_pos Mp 18)
    _ = E^18*(A*M)^18 := by ring
    _ < E^18*(Δ^12*m^18) := mul_lt_mul_of_pos_left h18 (pow_pos ep 18)
    _ = _ := by ring

theorem aspect_lower {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    (2:ℤ)^12*(SixGaps.gapProduct g)^4*(max (span g) (perp g))^18 <
      (cofactor g S)^18*(min (span g) (perp g))^18 := by
  let Δ := SixGaps.gapProduct g
  let M := max (span g) (perp g)
  let m := min (span g) (perp g)
  let P := DeterminantCredit.credit S g
  let I := incidenceProduct g
  let B := budget g
  let D := (Matrix.of g).det
  let X := I*B*P
  let A : ℤ := Int.gcd (residual g) (multiplier g S)
  have dp : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  obtain ⟨vp,hp⟩ := ResidualGapProduct.gap_pos hg 1
  have mp : 0 < m := lt_min vp hp
  have Mp : 0 < M := vp.trans_le (le_max_left _ _)
  have detp : 0 < D := RootDeterminant.det_pos_int hg
  have pairPos (f : Grid ℤ) (hf : SortedRootGrid f) : 0 < ∏ r, pairContent f r :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun p hp =>
      pow_pos (by exact_mod_cast ((mem_pairPrimes hf _ _ p).mp hp).1.pos) _
  have ip : 0 < I := mul_pos (pairPos g hg) (pairPos _ (AxialSearch.transpose_grid hg))
  have bp : 0 < B := by
    unfold B budget blockProduct
    apply Finset.prod_pos
    intro q _
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast ((mem_blockPrimes hg q p).mp hp).1.pos) _
  have pp : 0 < P :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (hs p hp).1.pos) _
  have xp : 0 < X := mul_pos (mul_pos ip bp) pp
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < allRootSteps f := by
    have step {i k : Fin 3} (hik : i < k) : 0 < rootStepProduct f i k :=
      Finset.prod_pos fun j _ => sub_pos.mpr (hf.2.2.2.1 j hik)
    exact mul_pos (mul_pos (step (by decide)) (step (by decide))) (step (by decide))
  have jp : 0 < rootSteps g := mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))
  have xj : X^2 ≤ rootSteps g := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) jp.le
    have i7 : I^4 ≤ I^7 := pow_le_pow_right₀ (by omega) (by decide)
    calc
      (X^2)^2 = P^4*(I^4*B^4) := by dsimp [X]; ring
      _ ≤ P^4*(I^7*B^4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i7 (by positivity)) (by positivity)
      _ ≤ _ := Int.le_of_dvd (pow_pos jp 2) (joint_steps hg S hs)
  have sh : (X*M)^2 < Δ*m^2 := by
    calc
      _ = M^2*X^2 := by ring
      _ ≤ M^2*rootSteps g := mul_le_mul_of_nonneg_left xj (sq_nonneg _)
      _ < m^2*Δ := aspect_steps hg
      _ = _ := mul_comm _ _
  have rp := residual_pos hg
  have ap : 0 < A := by dsimp [A]; exact_mod_cast Int.gcd_pos_of_ne_zero_left (multiplier g S) rp.ne'
  have eq : cofactor g S*A = residual g := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have ep : 0 < cofactor g S := pos_of_mul_pos_left (eq ▸ rp) ap.le
  exact size_algebra dp detp xp mp Mp ap ep
    (Int.le_of_dvd (mul_pos detp xp) (Int.gcd_dvd_right _ _)) eq
    (residual_ninth hg) (WholeSquareUniformGap.det_sixth_lt_product hg) sh

#print axioms aspect_lower

end OMA.SemiMagicCubes.WholeSquareAspectResidual
