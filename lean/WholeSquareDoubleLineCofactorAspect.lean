import WholeSquareDoubleLineCofactorBudget
import WholeSquareCubicCofactor

/-! The aspect-sensitive height lower bound survives removing every inert prime. -/
namespace OMA.SemiMagicCubes.WholeSquareDoubleLineCofactorAspect

open ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedResidualHeight
open WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorBudget
open WholeSquarePairContentHeight WholeSquareLineContentHeight WholeSquareRectangleContent
open WholeSquareOuterSpanFloor

noncomputable def afterInert (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  cofactor g S / inertPart g S

theorem after_inert_factor (g : Grid ℤ) (S : Finset ℕ) :
    afterInert g S * inertPart g S = cofactor g S :=
  Int.ediv_mul_cancel inert_part_dvd

private theorem part_pos (g : Grid ℤ) (S : Finset ℕ) : 0 < inertPart g S := by
  change 0 < ∏ p ∈ (cofactor g S).natAbs.primeFactors.filter (fun p => p % 3 = 2),
    (p : ℤ)^padicValInt p (cofactor g S)
  exact Finset.prod_pos fun p h => pow_pos
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos) _

theorem after_inert_no_inert {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    {p : ℕ} [hp : Fact p.Prime] (hi : p % 3 = 2) : ¬ (p : ℤ) ∣ afterInert g S := by
  intro hd
  let E := cofactor g S
  let v := padicValInt p E
  have e0 : E ≠ 0 := (WholeSquareCubicCofactor.pos hg S).ne'
  have e : (p : ℤ) ∣ E := by
    rw [show E=afterInert g S*inertPart g S from (after_inert_factor g S).symm]
    exact dvd_mul_of_dvd_left hd _
  have mem : p ∈ E.natAbs.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp.out, by simpa using Int.natAbs_dvd_natAbs.mpr e, Int.natAbs_ne_zero.mpr e0⟩
  have j : (p : ℤ)^v ∣ inertPart g S := Finset.dvd_prod_of_mem _
    (Finset.mem_filter.mpr ⟨mem,hi⟩)
  have impossible : (p : ℤ)^(v+1) ∣ E := by
    rw [pow_succ',show E=afterInert g S*inertPart g S from (after_inert_factor g S).symm]
    exact mul_dvd_mul hd j
  have le : v+1 ≤ v := ((padicValInt_dvd_iff _ _).mp impossible).resolve_left e0
  omega

private theorem after_inert_pos {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    0 < afterInert g S :=
  pos_of_mul_pos_left ((after_inert_factor g S).symm ▸ WholeSquareCubicCofactor.pos hg S) (part_pos g S).le

/-- The extra inert extraction uses the same aspect budget as the original cofactor. -/
theorem aspect_lower_after_inert {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (2:ℤ)^12*(SixGaps.gapProduct g)^4*(maxSpan g)^18 <
      (afterInert g S)^18*(minSpan g)^18 := by
  let Δ := SixGaps.gapProduct g
  let M := maxSpan g
  let m := minSpan g
  let D := (Matrix.of g).det
  let I := incidenceProduct g
  let B := budget g
  let P := DeterminantCredit.credit S g
  let J := inertPart g S
  let X := I*B*P*J
  let G : ℤ := Int.gcd (residual g) (multiplier g S)
  let A := G*J
  let Q := afterInert g S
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
  have jp : 0 < J := part_pos g S
  have xp : 0 < X := mul_pos (mul_pos (mul_pos ip bp) pp) jp
  have sp (f : Grid ℤ) (hf : SortedRootGrid f) : 0 < allRootSteps f := by
    have d {i k : Fin 3} (ik : i<k) : 0 < rootStepProduct f i k :=
      Finset.prod_pos fun j _ => sub_pos.mpr (hf.2.2.2.1 j ik)
    exact mul_pos (mul_pos (d (by decide)) (d (by decide))) (d (by decide))
  have rp : 0 < rootSteps g := mul_pos (sp g hg) (sp _ (AxialSearch.transpose_grid hg))
  have xs : X^2 ≤ rootSteps g := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) rp.le
    have i7 : I^4 ≤ I^7 := pow_le_pow_right₀ (by omega) (by decide)
    calc
      (X^2)^2 = (P^4*(I^4*B^4))*J^4 := by dsimp [X]; ring
      _ ≤ (P^4*(I^7*B^4))*J^4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i7 (by positivity)) (by positivity))
        (by positivity)
      _ ≤ _ := Int.le_of_dvd (pow_pos rp 2) (cofactor_joint_steps hg prim hs)
  have shape : (X*M)^2 < Δ*m^2 := by
    calc
      _ = M^2*X^2 := by ring
      _ ≤ M^2*rootSteps g := mul_le_mul_of_nonneg_left xs (sq_nonneg _)
      _ < m^2*Δ := WholeSquareAspectSteps.aspect_steps hg
      _ = _ := mul_comm _ _
  have gp : 0 < G := by
    dsimp [G]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (multiplier g S) (residual_pos hg).ne'
  have ap : 0 < A := mul_pos gp jp
  have qp : 0 < Q := after_inert_pos hg S
  have ale : A ≤ D*X := by
    apply Int.le_of_dvd (mul_pos dp xp)
    have gg : G ∣ multiplier g S := Int.gcd_dvd_right _ _
    simpa only [A, X, multiplier, D, I, B, P, mul_assoc] using mul_dvd_mul gg (dvd_refl J)
  have eq : Q*A = residual g := by
    calc
      _ = (Q*J)*G := by dsimp [A]; ring
      _ = cofactor g S * G := by rw [show Q*J=cofactor g S from after_inert_factor g S]
      _ = _ := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have six : (A*M)^6 < Δ^4*m^6 := calc
    _ ≤ (D*(X*M))^6 := pow_le_pow_left₀ (mul_pos ap Mp).le (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ale Mp.le) 6
    _ = D^6*((X*M)^2)^3 := by ring
    _ < Δ*(Δ*m^2)^3 := mul_lt_mul'' (WholeSquareUniformGap.det_sixth_lt_product hg)
      (pow_lt_pow_left₀ shape (sq_nonneg _) (by decide)) (pow_nonneg dp.le 6) (by positivity)
    _ = _ := by ring
  have h18 : (A*M)^18 < Δ^12*m^18 := by
    simpa only [mul_pow,← pow_mul] using
      pow_lt_pow_left₀ six (pow_nonneg (mul_pos ap Mp).le 6) (by decide : 3 ≠ 0)
  have lo := pow_lt_pow_left₀ (residual_ninth hg) (by positivity) (by decide : 2 ≠ 0)
  rw [← eq] at lo
  apply lt_of_mul_lt_mul_right (a := Δ^12) _ (pow_nonneg (ResidualGapProduct.gapProduct_pos hg).le 12)
  calc
    ((2:ℤ)^12*Δ^4*M^18)*Δ^12 = (64*Δ^8)^2*M^18 := by ring
    _ < ((Q*A)^9)^2*M^18 := mul_lt_mul_of_pos_right lo (pow_pos Mp 18)
    _ = Q^18*(A*M)^18 := by ring
    _ < Q^18*(Δ^12*m^18) := mul_lt_mul_of_pos_left h18 (pow_pos qp 18)
    _ = _ := by ring

/-- Cubic height control is needed only for the resulting split and ramified part. -/
theorem height_lower_after_inert {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (g 2 2)^88 < (afterInert g S)^27 := by
  have qp := after_inert_pos hg S
  have h := WholeSquareOuterSpanFloor.height_lower hg qp (aspect_lower_after_inert hg prim hs).le
  apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg qp.le 27)
  simpa only [← pow_mul] using h

#print axioms after_inert_factor
#print axioms after_inert_no_inert
#print axioms aspect_lower_after_inert
#print axioms height_lower_after_inert

end OMA.SemiMagicCubes.WholeSquareDoubleLineCofactorAspect
