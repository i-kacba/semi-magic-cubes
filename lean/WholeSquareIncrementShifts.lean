import WholeSquareIncrementDiscriminants

/-! Finite differences of the four readings at the southeast corner. -/
namespace OMA.SemiMagicCubes.WholeSquareIncrementShifts

open ResearchClaims WholeSquareIncrementDiscriminants

def reading (f : ℤ → ℤ) (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  defect f (g i j) (g i 2) (g 2 j) (g 2 2)

def drop (f : ℤ → ℤ) (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  reading f g i j-reading f g 1 1+f (g 1 2)-f (g i 2)+f (g 2 1)-f (g 2 j)

/-- The difference of two readings gives a centre shift after restoring the arm terms. -/
theorem drop_eq (f : ℤ → ℤ) (g : Grid ℤ) (i j : Fin 3) :
    drop f g i j = f (g 1 1)-f (g i j) := by
  unfold drop reading defect
  ring

/-- The three shifts are precisely the two inner axial gaps and their sum. -/
theorem three_shifts {g : Grid ℤ} (hg : SortedRootGrid g) :
    let H := g 2 1^3-g 2 0^3
    let V := g 1 2^3-g 0 2^3
    drop (fun x => x^3) g 1 0 = H ∧ drop (fun x => x^3) g 0 1 = V ∧
      drop (fun x => x^3) g 0 0 = H+V := by
  dsimp only
  simp only [drop_eq]
  constructor
  · linarith only [AxialSearch.rectangle hg 1 2 0 1]
  constructor
  · linarith only [AxialSearch.rectangle hg 0 1 1 2]
  · linarith only [AxialSearch.rectangle hg 1 2 0 1, AxialSearch.rectangle hg 0 1 0 2]

/-- The determinant of the three shifts observed at powers 1, 2 and 3
is independent of the centre after expressing it in ordinary drops. -/
theorem shift_det (g : Grid ℤ) :
    let d := fun i j => drop id g i j
    let e := fun i j => drop (fun x => x^2) g i j
    let s := fun i j => drop (fun x => x^3) g i j
    (!![d 1 0,e 1 0,s 1 0; d 0 1,e 0 1,s 0 1; d 0 0,e 0 0,s 0 0] : Matrix (Fin 3) (Fin 3) ℤ).det =
      -d 1 0*d 0 1*d 0 0*(d 0 1-d 1 0)*(d 0 0-d 1 0)*(d 0 0-d 0 1) := by
  dsimp only
  simp [Matrix.det_fin_three,drop_eq]
  ring

/-- Each weighted radical carries the square of its individual shifted root. -/
theorem square_reading {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (g i 2^2+g 2 j^2-g 2 2^2-reading (fun x => x^2) g i j)^3 =
      (g i 2^3+g 2 j^3-g 2 2^3)^2 := by
  have e : g i 2^3+g 2 j^3-g 2 2^3=g i j^3 := by
    linarith only [AxialSearch.rectangle hg i 2 j 2]
  rw [e]
  unfold reading defect
  ring

/-- Recover a cube root from its square and its cube. -/
theorem recover_cube {t w : ℚ} (t0 : t ≠ 0) (h : w^3=t^2) :
    (t/w)^3=t ∧ (t/w)^2=w := by
  have hw : w ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 t0) (by linarith only [h])
  constructor
  · rw [div_pow,h,show t^3=t*t^2 by ring]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ t0)
  · rw [div_pow,←h,show w^3=w*w^2 by ring]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hw)

/-- A three-term cancellation of squares cannot cancel the signed cubes
after adding a fourth positive root on the singleton side. -/
theorem triple_no_cancel {a b c d : ℝ} (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (dp : 0 < d)
    (hs : a^2+b^2=c^2) : a^3+b^3<c^3+d^3 := by
  have ac : a<c := by
    by_contra! h
    have e := pow_le_pow_left₀ cp.le h 2
    linarith only [hs,e,pow_pos bp 2]
  have bc : b<c := by
    by_contra! h
    have e := pow_le_pow_left₀ cp.le h 2
    linarith only [hs,e,pow_pos ap 2]
  nlinarith only [mul_lt_mul_of_pos_right ac (pow_pos ap 2),
    mul_lt_mul_of_pos_right bc (pow_pos bp 2),pow_pos dp 3,congrArg (c * ·) hs]

#print axioms drop_eq
#print axioms three_shifts
#print axioms shift_det
#print axioms square_reading
#print axioms recover_cube
#print axioms triple_no_cancel

end OMA.SemiMagicCubes.WholeSquareIncrementShifts
