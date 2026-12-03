import WholeSquareUncreditedGapNorm
import WholeSquareSecantArea

/-! The shared norm-determinant inequality and its ordinary norm-factor consequence. -/
namespace OMA.SemiMagicCubes.WholeSquareUncreditedGapNorm

open ResearchClaims WholeSquareMixedMinor
open SixGapSharpness (indexPair)
open WholeSquareLineContentHeight (rootStepProduct allRootSteps)
open WholeSquarePairContentHeight (rootSteps)
open scoped BigOperators

theorem colAffine_pos {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) : 0 < colAffine g j := by
  let i := (indexPair j).1
  let k := (indexPair j).2
  let V := SixGaps.gap (SixGaps.transpose g) j
  have level (l : Fin 3) : g l k ^ 3 = g l i ^ 3 + V := by
    have e := WholeSquarePhasePartition.gap_eq_cubes (AxialSearch.transpose_grid hg) j l
    change V = g l k ^ 3 - g l i ^ 3 at e
    linarith only [e]
  have pos := (WholeSquareSecantArea.secant_area (hg.2.2.2.1 i) (hg.2.2.2.1 k)
    (hg.2.1 0 i) (hg.2.1 0 k) (ResidualGapProduct.gap_pos hg j).2 level).1
  simpa only [WholeSquareSecantArea.area, colAffine, step, i, k, mul_comm,
    show indexPair 0 = (0, 1) from rfl, show indexPair 2 = (1, 2) from rfl] using pos

theorem rowAffine_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) : 0 < rowAffine g i :=
  colAffine_pos (AxialSearch.transpose_grid hg) i

theorem rectDelta_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    0 < rectDelta g i j := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  let c := (indexPair j).1
  let d := (indexPair j).2
  have strict := mixed_difference_pos (g a c) (g a d) (g b c) (g b d)
    (hg.2.1 a c) (hg.2.2.1 a (pair_order j)) (hg.2.2.2.1 c (pair_order i))
    (by linarith only [AxialSearch.rectangle hg a b c d])
  change 0 < (g b c - g a c) - (g b d - g a d)
  linarith only [strict]

theorem rectMinor_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    0 < rectMinor g i j := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  let c := (indexPair j).1
  let d := (indexPair j).2
  exact (WholeSquareUniformGap.minor (hg.2.1 a c) (hg.2.1 b d)
    (hg.2.2.1 a (pair_order j)) (hg.2.2.2.1 c (pair_order i))
    (by linarith only [AxialSearch.rectangle hg a b c d])).1

theorem affine_pair_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    rowAffine g i * colAffine g j < (Matrix.of g).det * rectDelta g i j := by
  rw [bordered_identity]
  exact lt_add_of_pos_left _ (mul_pos (minor_pos_int hg) (rectMinor_pos hg i j))

theorem affine_products_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    colAffineProduct g * rowAffineProduct g <
      (Matrix.of g).det^3 * rectDelta g 0 2 * rectDelta g 2 0 * rectDelta g 1 1 := by
  let D := (Matrix.of g).det
  have lo (i j : Fin 3) := affine_pair_bound hg i j
  have L (i j : Fin 3) := mul_pos (rowAffine_pos hg i) (colAffine_pos hg j)
  calc
    _ = (rowAffine g 0 * colAffine g 2) * (rowAffine g 2 * colAffine g 0) *
          (rowAffine g 1 * colAffine g 1) := by
      simp only [colAffineProduct, rowAffineProduct, Fin.prod_univ_three]
      ring
    _ < (D * rectDelta g 0 2) * (D * rectDelta g 2 0) * (D * rectDelta g 1 1) :=
      mul_lt_mul'' (mul_lt_mul'' (lo 0 2) (lo 2 0) (L 0 2).le (L 2 0).le)
        (lo 1 1) (mul_pos (L 0 2) (L 2 0)).le (L 1 1).le
    _ = _ := by dsimp [D]; ring

theorem affine_bound_amgm {g : Grid ℤ} (hg : SortedRootGrid g) :
    4 * ((Matrix.of g).det^3 * rectDelta g 0 2 * rectDelta g 2 0 * rectDelta g 1 1) ≤
      (Matrix.of g).det^3 * (rectDelta g 1 1)^3 := by
  let y := rectDelta g 0 2
  let z := rectDelta g 2 0
  let S := rectDelta g 1 1
  let D := (Matrix.of g).det
  have p := rectDelta_pos hg
  have s : rectDelta g 0 0 + y + z + rectDelta g 2 2 = S := by
    change (g 1 0-g 0 0-(g 1 1-g 0 1)) + (g 1 1-g 0 1-(g 1 2-g 0 2)) +
      (g 2 0-g 1 0-(g 2 1-g 1 1)) + (g 2 1-g 1 1-(g 2 2-g 1 2)) =
      g 2 0 - g 0 0 - (g 2 2 - g 0 2)
    ring
  have le : y+z ≤ S := by
    have h₀ := p 0 0
    have h₂ := p 2 2
    linarith only [s, h₀, h₂]
  have yz : 4*y*z ≤ S^2 :=
    (show 4*y*z ≤ (y+z)^2 by nlinarith only [sq_nonneg (y-z)]).trans
      (pow_le_pow_left₀ (add_nonneg (p 0 2).le (p 2 0).le) le 2)
  have pos : 0 ≤ D^3*S :=
    mul_nonneg (pow_nonneg (RootDeterminant.det_pos_int hg).le 3) (p 1 1).le
  change 4*(D^3*y*z*S) ≤ D^3*S^3
  calc
    _ = (4*y*z)*(D^3*S) := by ring
    _ ≤ S^2*(D^3*S) := mul_le_mul_of_nonneg_right yz pos
    _ = _ := by ring

private theorem all_steps_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < allRootSteps g := by
  have one {i k : Fin 3} (h : i < k) : 0 < rootStepProduct g i k :=
    Finset.prod_pos fun j _ => sub_pos.mpr (hg.2.2.2.1 j h)
  exact mul_pos (mul_pos (one (by decide)) (one (by decide))) (one (by decide))

theorem abs_normDet_times_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    |normDet g| * allRootSteps g = verticalGapProduct g * colAffineProduct g := by
  have rhs : 0 < verticalGapProduct g * colAffineProduct g :=
    mul_pos (Finset.prod_pos fun i _ => (ResidualGapProduct.gap_pos hg i).1)
      (Finset.prod_pos fun j _ => colAffine_pos hg j)
  calc
    _ = |normDet g * allRootSteps g| := by rw [abs_mul, abs_of_pos (all_steps_pos hg)]
    _ = _ := by rw [normDet_times_steps hg, abs_neg, abs_of_pos rhs]

theorem joint_norm_identity {g : Grid ℤ} (hg : SortedRootGrid g) :
    |normDet g * normDet (SixGaps.transpose g)| * rootSteps g =
      SixGaps.gapProduct g * (colAffineProduct g * rowAffineProduct g) := by
  rw [abs_mul]
  unfold rootSteps
  calc
    _ = (|normDet g| * allRootSteps g) *
          (|normDet (SixGaps.transpose g)| * allRootSteps (SixGaps.transpose g)) := by ring
    _ = _ := by
      rw [abs_normDet_times_steps hg,
        abs_normDet_times_steps (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg)]
      unfold SixGaps.gapProduct verticalGapProduct colAffineProduct rowAffineProduct rowAffine
      ring

theorem joint_norm_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    |normDet g * normDet (SixGaps.transpose g)| * rootSteps g <
      SixGaps.gapProduct g *
        ((Matrix.of g).det^3 * rectDelta g 0 2 * rectDelta g 2 0 * rectDelta g 1 1) := by
  rw [joint_norm_identity hg]
  exact mul_lt_mul_of_pos_left (affine_products_bound hg) (ResidualGapProduct.gapProduct_pos hg)

theorem joint_norm_amgm {g : Grid ℤ} (hg : SortedRootGrid g) :
    4 * (|normDet g * normDet (SixGaps.transpose g)| * rootSteps g) <
      SixGaps.gapProduct g * ((Matrix.of g).det^3 * (rectDelta g 1 1)^3) := by
  calc
    _ < 4 * (SixGaps.gapProduct g *
        ((Matrix.of g).det^3 * rectDelta g 0 2 * rectDelta g 2 0 * rectDelta g 1 1)) :=
      mul_lt_mul_of_pos_left (joint_norm_bound hg) (by decide)
    _ = SixGaps.gapProduct g *
        (4 * ((Matrix.of g).det^3 * rectDelta g 0 2 * rectDelta g 2 0 * rectDelta g 1 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (affine_bound_amgm hg) (ResidualGapProduct.gapProduct_pos hg).le

open WholeSquarePhasePartition (N0 n q q_cast gcdThree) in
theorem N0_dvd_normDet {g : Grid ℤ} (hg : SortedRootGrid g) :
    (N0 g : ℤ) ∣ normDet g := by
  have take (i j : Fin 3) : n g i ∣ q g i j := by
    rcases three_labels j with rfl | rfl | rfl
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have divides (i j : Fin 3) : (n g i : ℤ) ∣ normEntry g i j := by
    change (n g i : ℤ) ∣ g (indexPair i).1 j ^ 2 +
      g (indexPair i).1 j * g (indexPair i).2 j + g (indexPair i).2 j ^ 2
    rw [← q_cast hg i j]
    exact_mod_cast take i j
  let W (i j : Fin 3) := normEntry g i j / (n g i : ℤ)
  have matrix : Matrix.of (normEntry g) = Matrix.of (fun i j => (n g i : ℤ)*W i j) := by
    ext i j
    exact (Int.mul_ediv_cancel' (divides i j)).symm
  have detEq : (Matrix.of (fun i j => (n g i : ℤ)*W i j)).det =
      (∏ i, (n g i : ℤ)) * (Matrix.of W).det := by
    simpa only [Matrix.of_apply] using
      Matrix.det_mul_column (fun i => (n g i : ℤ)) (Matrix.of W)
  unfold normDet N0
  rw [matrix, detEq, Nat.cast_prod]
  first | exact dvd_mul_left _ _ | exact dvd_mul_right _ _

open WholeSquarePhasePartition (N0) in
theorem joint_N0_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    4 * (((N0 g : ℤ) * (N0 (SixGaps.transpose g) : ℤ)) * rootSteps g) <
      SixGaps.gapProduct g * ((Matrix.of g).det^3 * (rectDelta g 1 1)^3) := by
  let X := normDet g * normDet (SixGaps.transpose g)
  have Apos : 0 < rootSteps g :=
    mul_pos (all_steps_pos hg) (all_steps_pos (AxialSearch.transpose_grid hg))
  have mulPos : 0 < |X| * rootSteps g := by
    change 0 < |normDet g * normDet (SixGaps.transpose g)| * rootSteps g
    rw [joint_norm_identity hg]
    exact mul_pos (ResidualGapProduct.gapProduct_pos hg) (mul_pos
      (Finset.prod_pos fun j _ => colAffine_pos hg j)
      (Finset.prod_pos fun i _ => rowAffine_pos hg i))
  have pos : 0 < |X| := pos_of_mul_pos_left mulPos Apos.le
  have d : ((N0 g : ℤ) * (N0 (SixGaps.transpose g) : ℤ)) ∣ X :=
    mul_dvd_mul (N0_dvd_normDet hg) (N0_dvd_normDet (AxialSearch.transpose_grid hg))
  have da : ((N0 g : ℤ) * (N0 (SixGaps.transpose g) : ℤ)) ∣ |X| := by
    by_cases h : 0 ≤ X
    · simpa only [abs_of_nonneg h] using d
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact dvd_neg.mpr d
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Int.le_of_dvd pos da) Apos.le)
    (by decide : (0 : ℤ) ≤ 4)).trans_lt (joint_norm_amgm hg)

#print axioms colAffine_pos
#print axioms affine_pair_bound
#print axioms affine_products_bound
#print axioms affine_bound_amgm
#print axioms joint_norm_identity
#print axioms joint_norm_bound
#print axioms joint_norm_amgm
#print axioms N0_dvd_normDet
#print axioms joint_N0_bound

end OMA.SemiMagicCubes.WholeSquareUncreditedGapNorm
