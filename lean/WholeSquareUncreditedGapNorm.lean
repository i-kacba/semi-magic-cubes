import WholeSquarePhasePartitionTotal
import WholeSquareMixedDistortion

/-! Indexed Desnanot–Jacobi and the signed reciprocal norm determinant. -/
namespace OMA.SemiMagicCubes.WholeSquareUncreditedGapNorm

open ResearchClaims WholeSquareMixedMinor
open SixGapSharpness (indexPair)
open WholeSquareLineContentHeight (allRootSteps rootStepProduct)
open scoped BigOperators

@[local simp] private theorem pair_zero : indexPair 0 = (0, 1) := rfl
@[local simp] private theorem pair_one : indexPair 1 = (0, 2) := rfl
@[local simp] private theorem pair_two : indexPair 2 = (1, 2) := rfl

theorem three_labels : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
theorem pair_order (i : Fin 3) : (indexPair i).1 < (indexPair i).2 := by
  rcases three_labels i with rfl | rfl | rfl <;> decide

def step {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  g (indexPair i).2 j - g (indexPair i).1 j

def rectDelta {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  step g i (indexPair j).1 - step g i (indexPair j).2

def rectMinor {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  g (indexPair i).1 (indexPair j).2 * g (indexPair i).2 (indexPair j).1 -
    g (indexPair i).1 (indexPair j).1 * g (indexPair i).2 (indexPair j).2

def colAffine {R : Type} [Ring R] (g : Grid R) (j : Fin 3) : R :=
  step g 0 (indexPair j).1 * step g 2 (indexPair j).2 -
    step g 0 (indexPair j).2 * step g 2 (indexPair j).1

def rowAffine {R : Type} [Ring R] (g : Grid R) (i : Fin 3) : R :=
  colAffine (SixGaps.transpose g) i

def affineMatrix {R : Type} [Ring R] (g : Grid R) (j : Fin 3) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i k =>
    if k.val = 0 then 1 else if k.val = 1 then g i (indexPair j).1 else g i (indexPair j).2

theorem colAffine_eq_det {R : Type} [CommRing R] (g : Grid R) (j : Fin 3) :
    colAffine g j = (affineMatrix g j).det := by
  have zero (i : Fin 3) : affineMatrix g j i 0 = 1 := rfl
  have one (i : Fin 3) : affineMatrix g j i 1 = g i (indexPair j).1 := rfl
  have two (i : Fin 3) : affineMatrix g j i 2 = g i (indexPair j).2 := rfl
  rw [Matrix.det_fin_three]
  simp only [zero, one, two, colAffine, step, pair_zero, pair_two]
  ring

theorem rowAffine_eq_det {R : Type} [CommRing R] (g : Grid R) (i : Fin 3) :
    rowAffine g i = (affineMatrix (SixGaps.transpose g) i).det :=
  colAffine_eq_det _ _

set_option maxHeartbeats 1500000 in
/-- The bordered identity holds for all nine rectangles with the same sign. -/
theorem bordered_identity {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) :
    (Matrix.of g).det * rectDelta g i j =
      minor g * rectMinor g i j + rowAffine g i * colAffine g j := by
  rw [Matrix.det_fin_three]
  rcases three_labels i with rfl | rfl | rfl <;> rcases three_labels j with rfl | rfl | rfl <;>
    simp only [Matrix.of_apply, rectDelta, rectMinor, rowAffine, colAffine, step, SixGaps.transpose,
      pair_zero, pair_one, pair_two, minor, m,
      show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
      show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl] <;> ring

def quad {R : Type} [Ring R] (a b : R) : R := a^2 + a*b + b^2

def normEntry {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  quad (g (indexPair i).1 j) (g (indexPair i).2 j)

def normDet {R : Type} [CommRing R] (g : Grid R) : R := (Matrix.of (normEntry g)).det

def verticalGapProduct (g : Grid ℤ) : ℤ := ∏ i, SixGaps.gap g i

def colAffineProduct {R : Type} [CommRing R] (g : Grid R) : R := ∏ j, colAffine g j

def rowAffineProduct {R : Type} [CommRing R] (g : Grid R) : R := ∏ i, rowAffine g i

theorem step_norm {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    step g i j * normEntry g i j = SixGaps.gap g i := by
  rw [WholeSquarePhasePartition.gap_eq_cubes hg i j]
  unfold step normEntry quad
  ring

private def remaining {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  if i.val = 0 then step g 1 j * step g 2 j
  else if i.val = 1 then step g 0 j * step g 2 j
  else step g 0 j * step g 1 j

private def columnSteps (g : Grid ℤ) (j : Fin 3) : ℤ :=
  step g 0 j * step g 1 j * step g 2 j

private theorem column_steps_eq (g : Grid ℤ) : (∏ j, columnSteps g j) = allRootSteps g := by
  simp only [Fin.prod_univ_three, columnSteps, step, allRootSteps, rootStepProduct,
    pair_zero, pair_one, pair_two]
  ring

private theorem column_scaled_eq {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    columnSteps g j * normEntry g i j = SixGaps.gap g i * remaining g i j := by
  have eq : columnSteps g j = step g i j * remaining g i j := by
    rcases three_labels i with rfl | rfl | rfl <;>
      norm_num [columnSteps, remaining] <;> ring
  rw [eq, ← step_norm hg i j]
  ring

set_option maxHeartbeats 1500000 in
/-- After clearing each reciprocal column by its three step factors, the
binary quadratic determinant is the negative of the three affine minors. -/
private theorem remaining_det {R : Type} [CommRing R] (g : Grid R) :
    (Matrix.of (remaining g)).det = -colAffineProduct g := by
  rw [Matrix.det_fin_three]
  norm_num [Fin.prod_univ_three, remaining, colAffineProduct, colAffine, step]
  ring

theorem normDet_times_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    normDet g * allRootSteps g = -(verticalGapProduct g * colAffineProduct g) := by
  have eq : Matrix.of (fun i j => columnSteps g j * normEntry g i j) =
      Matrix.of (fun i j => SixGaps.gap g i * remaining g i j) := by
    ext i j
    exact column_scaled_eq hg i j
  have byColumns : (Matrix.of (fun i j => columnSteps g j * normEntry g i j)).det =
      (∏ j, columnSteps g j) * normDet g := by
    simpa only [Matrix.of_apply, normDet] using
      Matrix.det_mul_row (columnSteps g) (Matrix.of (normEntry g))
  have byRows : (Matrix.of (fun i j => SixGaps.gap g i * remaining g i j)).det =
      (∏ i, SixGaps.gap g i) * (Matrix.of (remaining g)).det := by
    simpa only [Matrix.of_apply] using
      Matrix.det_mul_column (SixGaps.gap g) (Matrix.of (remaining g))
  calc
    _ = (Matrix.of (fun i j => columnSteps g j * normEntry g i j)).det := by
      rw [byColumns, column_steps_eq]
      ring
    _ = (Matrix.of (fun i j => SixGaps.gap g i * remaining g i j)).det := congrArg Matrix.det eq
    _ = _ := by
      rw [byRows, remaining_det]
      unfold verticalGapProduct
      ring

#print axioms colAffine_eq_det
#print axioms rowAffine_eq_det
#print axioms bordered_identity
#print axioms normDet_times_steps

end OMA.SemiMagicCubes.WholeSquareUncreditedGapNorm
