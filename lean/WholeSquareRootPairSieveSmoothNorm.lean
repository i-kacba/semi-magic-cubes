import WholeSquareRootPairSieveNormBudget

/-! The norm saving leaves a complementary factor entirely in the small-prime part. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims PrimitiveRoots WholeSquareTransversalSum.Height
open scoped BigOperators

def stepLCMPart (g : Grid ℤ) : ℤ := axisStepLCM g * axisStepLCM (SixGaps.transpose g)

theorem joint_norm_step_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    (axisNormPart g * axisNormPart (SixGaps.transpose g))*stepLCMPart g = SixGaps.gapProduct g := by
  unfold stepLCMPart SixGaps.gapProduct
  have ht := axis_norm_step_factor (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg)
  rw [← axis_norm_step_factor hg,← ht]
  ring

theorem small_part_step_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    smallPart g = ((axisNormPart g*axisNormPart (SixGaps.transpose g))/largePart g)*stepLCMPart g := by
  have pp : 0<largePart g := by
    rw [largePart_prime_product hg]
    exact Finset.prod_pos (fun p h => by exact_mod_cast (mem_largePrimes h).1.pos)
  have d := Int.ediv_mul_cancel (large_part_dvd_joint_norm hg)
  apply mul_left_cancel₀ pp.ne'
  rw [large_small_factor hg,← mul_assoc,mul_comm (largePart g),d,joint_norm_step_factor hg]

private theorem stepLCMPart_nonneg (g : Grid ℤ) : 0 ≤ stepLCMPart g := by
  unfold stepLCMPart axisStepLCM
  exact mul_nonneg (Finset.prod_nonneg (fun _ _ => Int.natCast_nonneg _))
    (Finset.prod_nonneg (fun _ _ => Int.natCast_nonneg _))

/-- The joint upper bound expressed in terms of the remaining step lcms. -/
theorem joint_part_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    16*g 2 2*(largePart g*smallPart g)^5 < 27^10*(g 2 2)^60*(stepLCMPart g)^5 := by
  let P := axisNormPart g*axisNormPart (SixGaps.transpose g)
  let R := stepLCMPart g
  have f : P*R=SixGaps.gapProduct g := joint_norm_step_factor hg
  have product_pos : 0<P*R := f ▸ ResidualGapProduct.gapProduct_pos hg
  have pp : 0<P := pos_of_mul_pos_left product_pos (stepLCMPart_nonneg g)
  have rp : 0<R := pos_of_mul_pos_right product_pos pp.le
  have h : 16*g 2 2*P^5<27^10*(g 2 2)^60 := joint_norm_height hg prim
  rw [large_small_factor hg,← f,mul_pow,← mul_assoc]
  exact mul_lt_mul_of_pos_right h (pow_pos rp 5)

theorem step_lcm_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    16^3*(g 2 2)^23 < 27^30*(stepLCMPart g)^15 := by
  let Z := g 2 2
  let R := stepLCMPart g
  let Δ := SixGaps.gapProduct g
  have zp : 0<Z := hg.2.1 _ _
  have dp : 0<Δ := ResidualGapProduct.gapProduct_pos hg
  have low : Z^200<Δ^15 := by
    have x := pow_lt_pow_left₀ (height_fortieth hg) (pow_nonneg zp.le 40) (by decide : 5≠0)
    simpa only [← pow_mul] using x
  have upper : 16*Z*Δ^5 < (27^10*Z^60)*R^5 := by
    simpa only [large_small_factor hg] using joint_part_budget hg prim
  have cube := pow_lt_pow_left₀ upper (by positivity : 0≤16*Z*Δ^5) (by decide : 3≠0)
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 180)).mp
  calc
    (16^3*Z^23)*Z^180 = (16^3*Z^3)*Z^200 := by ring
    _ < (16^3*Z^3)*Δ^15 := mul_lt_mul_of_pos_left low (by positivity)
    _ = (16*Z*Δ^5)^3 := by ring
    _ < ((27^10*Z^60)*R^5)^3 := cube
    _ = (27^30*R^15)*Z^180 := by ring

theorem small_part_norm_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    16^3*(g 2 2)^23 < 27^30*(smallPart g)^15 := by
  have up : 0<smallPart g := by
    unfold smallPart WholeSquareSplitPhase.selectedPart
    exact Finset.prod_pos (fun p h => pow_pos (by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos) _)
  have dvd : stepLCMPart g∣smallPart g := by
    conv_rhs => rw [small_part_step_factor hg]
    exact dvd_mul_left _ _
  have b := pow_le_pow_left₀ (stepLCMPart_nonneg g) (Int.le_of_dvd up dvd) 15
  exact (step_lcm_height hg prim).trans_le (mul_le_mul_of_nonneg_left b (by decide))

theorem step_lcm_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) {C : ℤ}
    (h : (stepLCMPart g)^5≤C*(g 2 2)^6) : 16^3*(g 2 2)^5 < 27^30*C^3 := by
  let Z := g 2 2
  let R := stepLCMPart g
  have zp : 0<Z := hg.2.1 _ _
  have b := pow_le_pow_left₀ (pow_nonneg (stepLCMPart_nonneg g) 5) h 3
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 18)).mp
  calc
    (16^3*Z^5)*Z^18 = 16^3*Z^23 := by ring
    _ < 27^30*R^15 := step_lcm_height hg prim
    _ = 27^30*(R^5)^3 := by ring
    _ ≤ 27^30*(C*Z^6)^3 := mul_le_mul_of_nonneg_left b (by decide)
    _ = (27^30*C^3)*Z^18 := by ring

#print axioms joint_norm_step_factor
#print axioms small_part_step_factor
#print axioms joint_part_budget
#print axioms step_lcm_height
#print axioms small_part_norm_height
#print axioms step_lcm_cutoff

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
