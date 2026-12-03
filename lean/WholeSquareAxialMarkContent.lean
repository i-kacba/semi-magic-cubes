import WholeSquareAxialDenominatorHeight
import WholeSquareAxialPolarization

/-! Divisibility of a single rational mark, retaining the gcd of its endpoints. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialMarkContent

open WholeSquareAxialHeightBridge
open WholeSquareAxialDenominatorHeight (pair_height_exact)
open WholeSquareAxialRelationBudget (canonical_ge_lower lower)
open WholeSquareAxialPolarization (ratio_zsmul)
open ThreeRationalTranslates (CubeFree)

/-- Integer multiples on a reduced twist pay a quadratic height cost. -/
theorem multiple_height {d m : ℕ} (d3 : 3 ≤ d) (mp : 0 < m) (df : CubeFree d)
    {x y : ℤ} (xp : 0 < x) (xy : x < y) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3)
    {n : ℤ} {Q : Point d} (multiple : scaledMark (by omega) mp gap = n • Q) :
    (n:ℝ)^2 * lower d ≤ Real.log ((y:ℝ)/(Int.gcd x y:ℝ)) + Real.log 3/3 := by
  have dp : 0 < d := by omega
  have dn : (d:ℚ) ≠ 0 := by positivity
  let P := scaledMark dp mp gap
  have Qn : Q ≠ 0 := by
    intro hz
    rw [hz, zsmul_zero] at multiple
    simp [scaledMark, marked] at multiple
  have hp := pair_height_exact dn xp xy (scaled_mark_rep dp mp gap)
  change H P * (Int.gcd x y:ℝ) = y at hp
  have yn : (y:ℝ) ≠ 0 := by exact_mod_cast (xp.trans xy).ne'
  have gn : (Int.gcd x y:ℝ) ≠ 0 := by
    intro z
    rw [z,mul_zero] at hp
    exact yn hp.symm
  have he := (eq_div_iff gn).mpr hp
  have lo := canonical_ge_lower (m := 1) d3 (by decide) df (by norm_num) dn Qn
  calc
    _ ≤ (n:ℝ)^2 * ratioCanonical dn Q := mul_le_mul_of_nonneg_left lo (sq_nonneg _)
    _ = ratioCanonical dn P := by rw [←ratio_zsmul, ←multiple]
    _ ≤ _ := by simpa only [logH,he] using (ratioCanonical_comparison dn P).2

/-- A rational half bounds the cube-free core using the primitive endpoint height. -/
theorem double_core {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    {x y : ℤ} (xp : 0 < x) (xy : x < y) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3)
    {Q : Point d} (half : scaledMark dp mp gap = Q+Q) :
    (d:ℝ)^4 * (Int.gcd x y:ℝ)^3 ≤ 3456*(y:ℝ)^3 := by
  have dn : (d:ℚ) ≠ 0 := by positivity
  let P := scaledMark dp mp gap
  have Qn : Q ≠ 0 := by
    intro hz
    rw [hz,zero_add] at half
    simp [scaledMark,marked] at half
  have lo : (d:ℝ) ≤ 2*(H Q)^3 := cube_free_H (m:=1) dp (by decide) df (by norm_num) Qn
  have hi : H Q^4 ≤ 6*H P := by simpa only [P,half] using (H_double dn Q).1
  have hp := pair_height_exact dn xp xy (scaled_mark_rep dp mp gap)
  change H P * (Int.gcd x y:ℝ) = y at hp
  have bound : (d:ℝ)^4 ≤ 3456*(H P)^3 := calc
    _ ≤ (2*(H Q)^3)^4 := pow_le_pow_left₀ (by positivity) lo 4
    _ = 16*(H Q^4)^3 := by ring
    _ ≤ 16*(6*H P)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 3) (by norm_num)
    _ = _ := by ring
  calc
    _ ≤ 3456*(H P)^3*(Int.gcd x y:ℝ)^3 :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = 3456*(y:ℝ)^3 := by rw [←hp]; ring

/-- Exact obstruction in the raw integers, homogeneous under common scaling. -/
theorem double_gap_step {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    {x y : ℤ} (xp : 0 < x) (xy : x < y) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3)
    {Q : Point d} (half : scaledMark dp mp gap = Q+Q) :
    y^5*(y-x)^4*(Int.gcd x y:ℤ)^3 < 3456*(m:ℤ)^12 := by
  have core : (d:ℤ)^4*(Int.gcd x y:ℤ)^3 ≤ 3456*y^3 := by
    exact_mod_cast double_core dp mp df xp xy gap half
  have yp : 0 < y := xp.trans xy
  have gp : 0 < (Int.gcd x y:ℤ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (show Int.gcd x y ≠ 0 by
      intro z
      have h := Int.gcd_dvd_left x y
      rw [z] at h
      simp at h
      omega))
  have sp := sub_pos.mpr xy
  have cut : y^2*(y-x) < (d:ℤ)*(m:ℤ)^3 := by
    rw [←gap]
    have pos := mul_pos sp (show 0 < x*y+x^2 by positivity)
    linarith only [show y^3-x^3-y^2*(y-x)=(y-x)*(x*y+x^2) by ring, pos]
  have lt := pow_lt_pow_left₀ cut (show 0 ≤ y^2*(y-x) by positivity) (show (4:ℕ) ≠ 0 by decide)
  have both := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right lt (pow_pos gp 3))
    (show ((d:ℤ)*(m:ℤ)^3)^4*(Int.gcd x y:ℤ)^3 ≤ 3456*y^3*(m:ℤ)^12 by
      calc
        _ = ((d:ℤ)^4*(Int.gcd x y:ℤ)^3)*(m:ℤ)^12 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right core (by positivity))
  apply (mul_lt_mul_iff_right₀ (pow_pos yp 3)).mp
  convert both using 1 <;> ring

open ResearchClaims (Grid SortedRootGrid)
open WholeSquareAxialRelationGrid (stripMark start finish ordered_endpoints physical_gap physical_class_ge_three)
open WholeSquareIntegralTwist (Models)
open WholeSquareBiaxialDescent (Axis)

/-- No strip content or marked rank is fixed in the index bound. -/
theorem grid_multiple {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)
    (s : Axis) (j : Fin 3) {n : ℤ} {Q : Point (M.d s)} (multiple : stripMark hg M s j = n • Q) :
    (n:ℝ)^2 * lower (M.d s) ≤
      Real.log ((finish g s j:ℝ)/(Int.gcd (start g s j) (finish g s j):ℝ)) + Real.log 3/3 :=
  multiple_height (physical_class_ge_three hg M s) (M.mp s) (M.free s)
    (ordered_endpoints hg s j).1 (ordered_endpoints hg s j).2
    ((physical_gap hg s j).trans (M.gap s)) multiple

/-- A common test for all eighteen possible endpoint pairs. -/
theorem grid_double_step {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)
    (s : Axis) (j : Fin 3) {Q : Point (M.d s)} (half : stripMark hg M s j = Q+Q) :
    (finish g s j)^5*(finish g s j-start g s j)^4*
      (Int.gcd (start g s j) (finish g s j):ℤ)^3 < 3456*(M.m s:ℤ)^12 :=
  double_gap_step (M.dp s) (M.mp s) (M.free s)
    (ordered_endpoints hg s j).1 (ordered_endpoints hg s j).2
    ((physical_gap hg s j).trans (M.gap s)) half

#print axioms grid_multiple
#print axioms grid_double_step


#print axioms multiple_height
#print axioms double_core
#print axioms double_gap_step

end OMA.SemiMagicCubes.WholeSquareAxialMarkContent
