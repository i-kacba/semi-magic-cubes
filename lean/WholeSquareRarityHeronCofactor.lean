import WholeSquareHeronPencil
import WholeSquareCofactorContentSplitControl

/-! Cross sums of the six pencil ordinates after removing the shared root.
The determinant and crossed differences use products from both axes. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityHeronCofactor

open ResearchClaims (Grid SortedRootGrid)
open WholeSquareHeronPencil (middle ord rowNode colNode physical_read)
abbrev I := Fin 3

variable {R : Type} [CommRing R]

def firstOther : I → I := ![1, 0, 0]
def secondOther : I → I := ![2, 2, 1]

def rowPair (x : Grid R) (i j : I) := x i (firstOther j) * x i (secondOther j)
def colPair (x : Grid R) (i j : I) := x (firstOther i) j * x (secondOther i) j
def reading (x : Grid R) (i j : I) := rowPair x i j - colPair x i j
def cubes (g : Grid R) : Grid R := fun i j => g i j ^ 3

theorem reading_norm (g : Grid R) (i j : I) :
    reading (cubes g) i j =
      (rowPair g i j - colPair g i j) *
      (rowPair g i j ^ 2 + rowPair g i j * colPair g i j + colPair g i j ^ 2) := by
  simp only [reading, rowPair, colPair, cubes]
  ring

theorem reading_additive (p q : I → R) (i j : I) :
    reading (fun i j => p i - q j) i j = WholeSquareHeronPencil.slope p q * (p i + q j) - middle p q := by
  fin_cases i <;> fin_cases j <;>
    simp [reading, rowPair, colPair, firstOther, secondOther, WholeSquareHeronPencil.slope, middle,
      WholeSquareHeronPencil.sum1, WholeSquareHeronPencil.sum2] <;> ring

theorem ordinate_sum {p q : I → R} {g : Grid R}
    (read : ∀ i j, p i - q j = g i j ^ 3) (i j : I) :
    ord p q (p i) + ord p q (q j) = 8 * WholeSquareHeronPencil.slope p q * reading (cubes g) i j := by
  have x : cubes g = fun i j => p i - q j := funext fun i => funext fun j => (read i j).symm
  rw [x, reading_additive]
  unfold ord
  ring

def crossDifference (x : Grid R) (i k j l : I) :=
  reading x i j - reading x i l - reading x k j + reading x k l

def readingMinor (x : Grid R) (i k j l : I) :=
  reading x i j * reading x k l - reading x i l * reading x k j

def readingDet (x : Grid R) : R := (Matrix.of (reading x)).det

theorem crossDifference_zero (p q : I → R) (i k j l : I) :
    crossDifference (fun i j => p i - q j) i k j l = 0 := by
  simp only [crossDifference, reading_additive]
  ring

theorem readingMinor_additive (p q : I → R) (i k j l : I) :
    readingMinor (fun i j => p i - q j) i k j l =
      WholeSquareHeronPencil.slope p q ^ 2 * (p k - p i) * (q j - q l) := by
  simp only [readingMinor, reading_additive]
  ring

theorem readingDet_zero (p q : I → R) :
    readingDet (fun i j => p i - q j) = 0 := by
  simp only [readingDet, Matrix.det_fin_three, Matrix.of_apply, reading_additive]
  ring

theorem physical_equations {g : Grid ℤ} (hg : SortedRootGrid g) :
    readingDet (cubes g) = 0 ∧ ∀ i k j l, crossDifference (cubes g) i k j l = 0 := by
  have x : cubes g = fun i j => rowNode g i - colNode g j :=
    funext fun i => funext fun j => (physical_read hg i j).symm
  rw [x]
  exact ⟨readingDet_zero _ _, crossDifference_zero _ _⟩

def pairedMinors (g : Grid ℤ) : ℤ :=
  readingMinor (cubes g) 0 1 0 1 *
    readingMinor (cubes g) 0 2 0 2 * readingMinor (cubes g) 1 2 1 2

/-- Pair the three axial gaps in increasing endpoint order. Any permutation
of the pairings gives the same product. -/
theorem paired_gap_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    pairedMinors g =
      WholeSquareHeronPencil.slope (rowNode g) (colNode g) ^ 6 * SixGaps.gapProduct g := by
  have x : cubes g = fun i j => rowNode g i - colNode g j :=
    funext fun i => funext fun j => (physical_read hg i j).symm
  rw [pairedMinors, x]
  simp only [readingMinor_additive]
  generalize WholeSquareHeronPencil.slope (rowNode g) (colNode g) = S
  simp [SixGaps.gapProduct, SixGaps.gap, SixGaps.transpose,
    indexPair, Fin.prod_univ_three, rowNode, colNode]
  ring

def normalizedMinors (g : Grid ℤ) : ℤ :=
  pairedMinors g / WholeSquareHeronPencil.slope (rowNode g) (colNode g) ^ 6

theorem normalized_gap_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    normalizedMinors g = SixGaps.gapProduct g := by
  let S := WholeSquareHeronPencil.slope (rowNode g) (colNode g)
  have diag : S = g 0 0 ^ 3 + g 1 1 ^ 3 + g 2 2 ^ 3 := by
    dsimp [S, WholeSquareHeronPencil.slope, WholeSquareHeronPencil.sum1]
    linear_combination physical_read hg 0 0 + physical_read hg 1 1 + physical_read hg 2 2
  have sp : 0 < S := by
    rw [diag]
    exact add_pos (add_pos (pow_pos (hg.2.1 0 0) 3) (pow_pos (hg.2.1 1 1) 3))
      (pow_pos (hg.2.1 2 2) 3)
  rw [normalizedMinors, paired_gap_product hg]
  change (S ^ 6 * SixGaps.gapProduct g) / S ^ 6 = _
  apply mul_left_cancel₀ (pow_ne_zero 6 sp.ne')
  exact Int.mul_ediv_cancel' (dvd_mul_right _ _)

theorem normalized_cofactor_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    {F : Finset ℕ} (hF : WholeSquareTwoAgreementResidual.Eligible g F) {p : ℕ} [Fact p.Prime] :
    padicValInt p (WholeSquareDoubleLineCofactorAspect.afterInert g F) =
      if p % 3 ≠ 2 ∧ p ∉ F then
        padicValInt p (normalizedMinors g) -
          padicValInt p (WholeSquarePhasePartition.determinantProduct g)
      else 0 := by
  rw [normalized_gap_product hg]
  exact WholeSquareUncreditedGap.Q_depth hg hF

/-- The additive value table with a single defect in the last corner. -/
def punctured (a b c d e t : R) : Grid R :=
  ![![a, a+b, a+c], ![a+d, a+d+b, a+d+c], ![a+e, a+e+b, a+e+c+t]]

theorem corner_readings (a b c d e t : R) :
    crossDifference (punctured a b c d e t) 0 2 0 2 = t*(d+c-e-b) ∧
    crossDifference (punctured a b c d e t) 0 2 1 2 = t*(d+c-e) ∧
    crossDifference (punctured a b c d e t) 1 2 0 2 = t*(c-e-b) ∧
    crossDifference (punctured a b c d e t) 1 2 1 2 = t*(c-e) := by
  simp [crossDifference, reading, rowPair, colPair, firstOther, secondOther, punctured]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem corner_divisors (a b c d e t k : ℤ) :
    (k ∣ crossDifference (punctured a b c d e t) 0 2 0 2) ∧
    (k ∣ crossDifference (punctured a b c d e t) 0 2 1 2) ∧
    (k ∣ crossDifference (punctured a b c d e t) 1 2 0 2) ∧
    (k ∣ crossDifference (punctured a b c d e t) 1 2 1 2) ↔
    (k ∣ t*(c-e)) ∧ (k ∣ t*b) ∧ (k ∣ t*d) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := corner_readings a b c d e t
  rw [h₀, h₁, h₂, h₃]
  constructor
  · rintro ⟨_, h₁, h₂, h₃⟩
    refine ⟨h₃, ?_, ?_⟩
    · rw [show t*b = t*(c-e)-t*(c-e-b) by ring]
      exact dvd_sub h₃ h₂
    · rw [show t*d = t*(d+c-e)-t*(c-e) by ring]
      exact dvd_sub h₁ h₃
  · rintro ⟨h, hb, hd⟩
    refine ⟨?_, ?_, ?_, h⟩
    · rw [show t*(d+c-e-b) = t*(c-e)+t*d-t*b by ring]
      exact dvd_sub (dvd_add h hd) hb
    · rw [show t*(d+c-e) = t*(c-e)+t*d by ring]
      exact dvd_add h hd
    · rw [show t*(c-e-b) = t*(c-e)-t*b by ring]
      exact dvd_sub h hb

theorem corner_detects_closure {a b c d e t : ℤ} (hb : b ≠ 0) :
    (∀ i k j l, crossDifference (punctured a b c d e t) i k j l = 0) ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨_, _, h₂, h₃⟩ := corner_readings a b c d e t
    rw [h 1 2 0 2] at h₂
    rw [h 1 2 1 2] at h₃
    have z : t*b = 0 := by linear_combination h₂ - h₃
    exact (mul_eq_zero.mp z).resolve_right hb
  · rintro rfl
    have x : punctured a b c d e (0 : ℤ) = fun i j =>
        (![a, a+d, a+e] : I → ℤ) i - (![0, -b, -c] : I → ℤ) j := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [punctured]
    rw [x]
    exact crossDifference_zero _ _

theorem determinant_defect (a b c d e t : R) :
    let S := 3*a+b+c+d+e
    let h := (a+b)*(a+c) - (a+d)*(a+e)
    let w := d+c-e-b
    readingDet (punctured a b c d e t) =
      b*d*t*(S^2*(w+c-e)+(h+S*w)*t) := by
  simp [readingDet, Matrix.det_fin_three, Matrix.of_apply, reading,
    rowPair, colPair, firstOther, secondOther, punctured]
  ring

open WholeSquareMovingUnits (rawRoot)
open WholeSquareXiaoEightGap (knownRoots)

/-- The integer filler already used to measure the relaxed cofactor. -/
def filled (n : ℤ) : Grid ℤ := fun i j =>
  if i = 2 ∧ j = 2 then 200000*n^2 else knownRoots n i j

theorem filled_eight (n : ℤ) (i j : I) (h : ¬ (i = 2 ∧ j = 2)) :
    cubes (filled n) i j = WholeSquarePivotDenominatorEscape.ellipse n i j := by
  simp only [cubes, filled, if_neg h]
  fin_cases i <;> fin_cases j <;> first | rfl | simp at h

theorem filled_residue {n : ℤ} (hn : n ≡ -1 [ZMOD 31]) :
    readingDet (cubes (fun i j => (filled n i j : ZMod 31))) = 16 := by
  have nc : (n : ZMod 31) = (-1 : ZMod 31) := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub n (-1) 31).mpr hn.dvd
  have x : (fun i j => (filled n i j : ZMod 31)) =
      (fun i j => (filled (-1) i j : ZMod 31)) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [filled, knownRoots, rawRoot, nc] <;> decide +kernel
  rw [x, readingDet, Matrix.det_fin_three]
  decide +kernel

theorem filled_det_ne_zero {n : ℤ} (hn : n ≡ -1 [ZMOD 31]) :
    readingDet (cubes (filled n)) ≠ 0 := by
  intro h
  have r := congrArg (fun z : ℤ => (z : ZMod 31)) h
  simp only [readingDet, Matrix.det_fin_three, Matrix.of_apply, reading, rowPair, colPair,
    cubes, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_zero] at r
  have z : readingDet (cubes (fun i j => (filled n i j : ZMod 31))) = 0 := by
    simpa only [readingDet, Matrix.det_fin_three, Matrix.of_apply, reading, rowPair,
      colPair, cubes] using r
  rw [filled_residue hn] at z
  exact (by decide : (16 : ZMod 31) ≠ 0) z

theorem control_det_ne_zero (n : ℤ) :
    readingDet (cubes (filled (WholeSquareCofactorContentSplit.controlParameter n))) ≠ 0 := by
  apply filled_det_ne_zero
  apply Int.modEq_iff_dvd.mpr
  use -7956092618920002103528687187924090880*n
  change -1 - (31*7956092618920002103528687187924090880*n-1) =
    31*(-7956092618920002103528687187924090880*n)
  ring

#print axioms reading_norm
#print axioms reading_additive
#print axioms ordinate_sum
#print axioms crossDifference_zero
#print axioms readingMinor_additive
#print axioms readingDet_zero
#print axioms physical_equations
#print axioms paired_gap_product
#print axioms normalized_gap_product
#print axioms normalized_cofactor_depth
#print axioms corner_readings
#print axioms corner_divisors
#print axioms corner_detects_closure
#print axioms determinant_defect
#print axioms filled_eight
#print axioms filled_residue
#print axioms filled_det_ne_zero
#print axioms control_det_ne_zero

end OMA.SemiMagicCubes.WholeSquareRarityHeronCofactor
