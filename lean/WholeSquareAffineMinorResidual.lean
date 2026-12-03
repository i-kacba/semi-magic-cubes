import WholeSquareAffineMinorFactors
import WholeSquareAffineMinorUnitHeight
import WholeSquareTransversalSumHeight

/-! A width bound for the actual captured factor and a lower bound for
the gap product left over from the compatible pairs. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorResidual

open ResearchClaims WholeSquareMixedMinor WholeSquareAffineMinorFactors

/-- The mixed minor itself satisfies the quartic height bound, even if
the only common ordinary step is one. -/
theorem minor_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    minor g * (g 2 2)^4 < (g 2 2-g 0 0)^6 := by
  let K := minor g
  let h : Grid ℤ := fun i j => K*g i j
  let W := g 2 2-g 0 0
  have kp : 0 < K := minor_pos_int hg
  have hh : SortedRootGrid h := (PrimitiveRoots.sorted_scale_iff kp).mpr hg
  have w : h 2 2-h 0 0=K*W := by dsimp [h,W]; ring
  have scale (u : ℤ) : minor (fun i j => u*g i j)=u^2*minor g := by
    unfold minor m
    ring
  have k : minor h=K^3 := by
    change minor (fun i j => K*g i j)=K^3
    rw [scale]
    change K^2*K=K^3
    ring
  have d : K^6 ∣ K^3*minor h := by rw [k,←pow_add]
  have b := WholeSquareAffineMinorUnitHeight.quartic_of_credit hh kp
    (pow_pos kp 3) w d
  change (K*g 2 2)^4 < K^3*W^6 at b
  have e : K^3*(K*(g 2 2)^4)<K^3*W^6 := by
    calc
      _ = (K*g 2 2)^4 := by ring
      _ < _ := b
  exact (mul_lt_mul_iff_right₀ (pow_pos kp 3)).mp e

theorem factor_pos (g : Grid ℤ) : 0 < capturedFactor g := by
  unfold capturedFactor
  exact Finset.prod_pos fun p hp =>
    pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _

/-- The arithmetic credit has its own absolute width budget. -/
theorem factor_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    capturedFactor g*(g 2 2)^4 < (g 2 2-g 0 0)^6 := by
  have d : capturedFactor g ∣ minor g :=
    (factor_dvd_captured hg).trans (Int.gcd_dvd_right _ _)
  exact (mul_le_mul_of_nonneg_right (Int.le_of_dvd (minor_pos_int hg) d)
    (by positivity)).trans_lt (minor_width hg)

theorem factor_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    capturedFactor g < (g 2 2)^2 := by
  let Z := g 2 2
  let W := Z-g 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have wp : 0 ≤ W := sub_nonneg.mpr (le_of_lt ((hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
    (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2))))
  have wz : W ≤ Z := sub_le_self _ (hg.2.1 0 0).le
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 4)).mp
  calc
    _ < W^6 := factor_width hg
    _ ≤ Z^6 := pow_le_pow_left₀ wp wz 6
    _ = _ := by ring

noncomputable def remainingFactor (g : Grid ℤ) : ℤ := SixGaps.gapProduct g / capturedFactor g

theorem factorization {g : Grid ℤ} (hg : SortedRootGrid g) :
    SixGaps.gapProduct g = capturedFactor g * remainingFactor g := by
  have d := (factor_dvd_captured hg).trans (Int.gcd_dvd_left _ _)
  rw [remainingFactor,mul_comm (capturedFactor g),Int.ediv_mul_cancel d]

theorem remaining_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < remainingFactor g := by
  have h := ResidualGapProduct.gapProduct_pos hg
  rw [factorization hg] at h
  exact pos_of_mul_pos_right h (factor_pos g).le

/-- The width-sensitive budget on the missed product holds at any
relative width and uses no common ordinary step. -/
theorem remaining_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^52 < remainingFactor g^3*(g 2 2-g 0 0)^18 := by
  let Z := g 2 2
  let W := Z-g 0 0
  let E := remainingFactor g
  let C := capturedFactor g
  have zp : 0 < Z := hg.2.1 2 2
  have ez : 0 < E := remaining_pos hg
  have d := WholeSquareTransversalSum.Height.height_fortieth hg
  rw [factorization hg] at d
  change Z^40 < (C*E)^3 at d
  have b : C*Z^4 < W^6 := factor_width hg
  calc
    _ = Z^40*Z^12 := by ring
    _ < (C*E)^3*Z^12 := mul_lt_mul_of_pos_right d (pow_pos zp 12)
    _ = E^3*(C*Z^4)^3 := by ring
    _ < E^3*(W^6)^3 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ b (mul_nonneg (factor_pos g).le (by positivity)) (by decide)) (pow_pos ez 3)
    _ = _ := by change E^3*(W^6)^3=E^3*W^18; ring

theorem remaining_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^34 < remainingFactor g^3 := by
  let Z := g 2 2
  let W := Z-g 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have wp : 0 ≤ W := sub_nonneg.mpr (le_of_lt ((hg.2.2.1 0 (by decide : (0:Fin 3)<2)).trans
    (hg.2.2.2.1 2 (by decide : (0:Fin 3)<2))))
  have wZ : W ≤ Z := sub_le_self _ (hg.2.1 0 0).le
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 18)).mp
  calc
    _ = Z^52 := by ring
    _ < remainingFactor g^3*W^18 := remaining_width hg
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp wZ 18)
      (pow_nonneg (remaining_pos hg).le 3)

theorem height_of_residual_cap {g : Grid ℤ} (hg : SortedRootGrid g) {A : ℤ}
    (cap : remainingFactor g ≤ A*(g 2 2)^11) : g 2 2 < A^3 := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 2 2
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 33)).mp
  calc
    _ = Z^34 := by ring
    _ < remainingFactor g^3 := remaining_height hg
    _ ≤ (A*Z^11)^3 := pow_le_pow_left₀ (remaining_pos hg).le cap 3
    _ = _ := by ring

#print axioms minor_width
#print axioms factor_pos
#print axioms factor_width
#print axioms factor_height
#print axioms factorization
#print axioms remaining_pos
#print axioms remaining_width
#print axioms remaining_height
#print axioms height_of_residual_cap

end OMA.SemiMagicCubes.WholeSquareAffineMinorResidual
