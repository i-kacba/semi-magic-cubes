import WholeSquareRootPairSieveSmoothNorm
import WholeSquareGapUpperProduct
import WholeSquareUncreditedGapNormBudget

/-! The ordinary far product and a joint norm/step bound from the two
reciprocal-norm determinants. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims WholeSquareGapUpperProduct WholeSquareUncreditedGapNorm
open WholeSquarePairContentHeight (rootSteps)
open WholeSquareLineContentHeight (allRootSteps rootStepProduct)
open scoped BigOperators

private def farAxisSteps (g : Grid ℤ) : ℤ :=
  ∏ r : Fin 3, step g r 2

private theorem far_axis_factor (g : Grid ℤ) :
    farProduct g = farAxisSteps g * farAxisSteps (SixGaps.transpose g) := by
  unfold farAxisSteps
  simp only [Fin.prod_univ_three]
  rfl

private theorem far_axis_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    farAxisSteps g ∣ axisStepLCM g := by
  unfold farAxisSteps axisStepLCM
  apply Finset.prod_dvd_prod_of_dvd
  intro r _
  have e := WholeSquarePhasePartition.d_cast hg r 2
  change (WholeSquarePhasePartition.d g r 2 : ℤ) = step g r 2 at e
  rw [← e]
  have h : WholeSquarePhasePartition.d g r 2 ∣ WholeSquarePhasePartition.l g r :=
    Nat.dvd_lcm_right _ _
  exact_mod_cast h

theorem far_product_dvd_step_lcm {g : Grid ℤ} (hg : SortedRootGrid g) :
    farProduct g ∣ stepLCMPart g := by
  rw [far_axis_factor]
  exact mul_dvd_mul (far_axis_dvd hg) (far_axis_dvd (AxialSearch.transpose_grid hg))

private theorem step_lcm_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < stepLCMPart g := by
  have h {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < axisStepLCM f := by
    unfold axisStepLCM
    apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.pos_of_ne_zero (WholeSquarePhasePartition.lcmThree_ne_zero
      (WholeSquarePhasePartition.pair_nz hf i 0).1
      (WholeSquarePhasePartition.pair_nz hf i 1).1
      (WholeSquarePhasePartition.pair_nz hf i 2).1)
  exact mul_pos (h hg) (h (AxialSearch.transpose_grid hg))

theorem step_lcm_square_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^2 ≤ 25*stepLCMPart g :=
  (far_product_floor hg).trans (mul_le_mul_of_nonneg_left
    (Int.le_of_dvd (step_lcm_pos hg) (far_product_dvd_step_lcm hg)) (by decide))

theorem step_lcm_cap_implies_height {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : (stepLCMPart g)^5 ≤ C*(g 2 2)^6) : (g 2 2)^4 ≤ 25^5*C := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 _ _
  have floor := pow_le_pow_left₀ (sq_nonneg Z) (step_lcm_square_floor hg) 5
  apply (mul_le_mul_iff_left₀ (pow_pos zp 6)).mp
  calc
    Z^4*Z^6 = (Z^2)^5 := by ring
    _ ≤ (25*stepLCMPart g)^5 := floor
    _ = 25^5*(stepLCMPart g)^5 := by rw [mul_pow]
    _ ≤ 25^5*(C*Z^6) := mul_le_mul_of_nonneg_left cap (by decide)
    _ = (25^5*C)*Z^6 := by ring

/-- Repeated ordinary factors, counted once in each step lcm, are bounded by
the two norm determinants. -/
theorem step_redundancy_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*rootSteps g < stepLCMPart g*((Matrix.of g).det*rectDelta g 1 1)^3 := by
  let B := axisNormPart g*axisNormPart (SixGaps.transpose g)
  have fac : B*stepLCMPart g = SixGaps.gapProduct g := joint_norm_step_factor hg
  have bp : 0 < B := pos_of_mul_pos_left
    (fac ▸ ResidualGapProduct.gapProduct_pos hg) (step_lcm_pos hg).le
  have h := joint_N0_bound hg
  rw [WholeSquarePhaseSize.norm_certificate_eq, WholeSquarePhaseSize.norm_certificate_eq,
    ← fac, ← mul_pow] at h
  apply (mul_lt_mul_iff_right₀ bp).mp
  calc
    B*(4*rootSteps g) = 4*(B*rootSteps g) := by ring
    _ < (B*stepLCMPart g)*((Matrix.of g).det*rectDelta g 1 1)^3 := h
    _ = _ := by ring

/-- The norm factor before taking its gcd at each axial gap. -/
def axisNormProduct (g : Grid ℤ) : ℤ :=
  ∏ r : Fin 3, ∏ j : Fin 3, normEntry g r j

private theorem axis_steps_eq (g : Grid ℤ) :
    allRootSteps g = ∏ r : Fin 3, ∏ j : Fin 3, step g r j := by
  simp only [allRootSteps,rootStepProduct,Fin.prod_univ_three,step]
  rfl

private theorem axis_gap_cube {g : Grid ℤ} (hg : SortedRootGrid g) :
    allRootSteps g * axisNormProduct g = (∏ r : Fin 3, SixGaps.gap g r)^3 := by
  rw [axis_steps_eq,axisNormProduct,← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro r _
  rw [← Finset.prod_mul_distrib]
  have e (j : Fin 3) : step g r j*normEntry g r j = SixGaps.gap g r := by
    rw [WholeSquarePhasePartition.gap_eq_cubes hg r j]
    unfold step normEntry quad
    ring
  simp_rw [e,Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- All full norm and step factors enter the same determinant bound. The
factor `axisNormPart g * axisNormPart (transpose g)` remains on the left. -/
theorem norm_step_gap_correlation {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*(axisNormPart g*axisNormPart (SixGaps.transpose g))*(SixGaps.gapProduct g)^2 <
      (axisNormProduct g*axisNormProduct (SixGaps.transpose g))*
        ((Matrix.of g).det*rectDelta g 1 1)^3 := by
  let Δ := SixGaps.gapProduct g
  let H := SixGaps.transpose g
  let B := axisNormPart g*axisNormPart H
  let N := axisNormProduct g*axisNormProduct H
  let E := (Matrix.of g).det*rectDelta g 1 1
  have dp : 0<Δ := ResidualGapProduct.gapProduct_pos hg
  have T : SortedRootGrid H := AxialSearch.transpose_grid hg
  have norm_pos {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < axisNormProduct f := by
    unfold axisNormProduct
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
      have x := hf.2.1 (SixGapSharpness.indexPair i).1 j
      have y := hf.2.1 (SixGapSharpness.indexPair i).2 j
      unfold normEntry quad
      positivity
  have np : 0<N := mul_pos (norm_pos hg) (norm_pos T)
  have fact : rootSteps g*N=Δ^3 := by
    calc
      _ = (allRootSteps g*axisNormProduct g)*(allRootSteps H*axisNormProduct H) := by
        dsimp [rootSteps,N,H]
        ring
      _ = Δ^3 := by rw [axis_gap_cube hg,axis_gap_cube T]; simp only [Δ,SixGaps.gapProduct,mul_pow,H]
  have h := joint_N0_bound hg
  rw [WholeSquarePhaseSize.norm_certificate_eq, WholeSquarePhaseSize.norm_certificate_eq] at h
  change 4*(B*rootSteps g)<Δ*((Matrix.of g).det^3*(rectDelta g 1 1)^3) at h
  rw [← mul_pow] at h
  apply (mul_lt_mul_iff_left₀ dp).mp
  calc
    (4*B*Δ^2)*Δ = (4*B)*Δ^3 := by ring
    _ = (4*(B*rootSteps g))*N := by rw [← fact]; ring
    _ < (Δ*E^3)*N := mul_lt_mul_of_pos_right h np
    _ = (N*E^3)*Δ := by ring

theorem determinant_norm_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ} (cp : 0 ≤ C)
    (cap : (axisNormProduct g*axisNormProduct (SixGaps.transpose g))*
      ((Matrix.of g).det*rectDelta g 1 1)^3 ≤
      (4*(axisNormPart g*axisNormPart (SixGaps.transpose g)))*(C*(g 2 2)^13)^2) :
    g 2 2 < C^3 := by
  have fac := joint_norm_step_factor hg
  have bp : 0 < axisNormPart g*axisNormPart (SixGaps.transpose g) :=
    pos_of_mul_pos_left (fac ▸ ResidualGapProduct.gapProduct_pos hg) (step_lcm_pos hg).le
  have h := (norm_step_gap_correlation hg).trans_le cap
  have hh := (mul_lt_mul_iff_right₀ (mul_pos (by decide : (0:ℤ)<4) bp)).mp h
  have u := (pow_lt_pow_iff_left₀ (ResidualGapProduct.gapProduct_pos hg).le
    (mul_nonneg cp (pow_nonneg (hg.2.1 2 2).le _)) (show 2≠0 by decide)).mp hh
  exact WholeSquareTransversalSum.Height.thirteenth_cutoff hg u.le

#print axioms far_product_dvd_step_lcm
#print axioms step_lcm_square_floor
#print axioms step_lcm_cap_implies_height
#print axioms step_redundancy_bound
#print axioms norm_step_gap_correlation
#print axioms determinant_norm_cutoff

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
