import WholeSquareMixedHeight

/-! A two-term rational correction usable simultaneously at all four interior
cells of a positive additive cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareGridApproximant

open ResearchClaims

/-- The numerator of C/A² + C²/A⁵ over the denominator A⁵. -/
def numerator (A C : ℤ) : ℤ := A^3*C+C^2

/-- The second correction removes the full quadratic term. The signs and
error constant hold for every positive mixed correction below the total. -/
theorem error_of_identity {A C m : ℤ} (mp : 0 < m) (ma : m < A)
    (eq : 3*C = 3*A^2*m-3*A*m^2+m^3) :
    let e := A^5*m-numerator A C
    0 < 3*e ∧ 3*e < 5*A^3*m^3 := by
  have ap : 0 < A := mp.trans ma
  have e : 9*(A^5*m-numerator A C) =
      m^3*(15*A^2*(A-m)+m^2*(6*A-m)) := by
    unfold numerator
    linear_combination -(3*A^3+3*C+ (3*A^2*m-3*A*m^2+m^3))*eq
  have low : 0 < m^3*(15*A^2*(A-m)+m^2*(6*A-m)) := by
    have a : 0 < A-m := sub_pos.mpr ma
    have b : 0 < 6*A-m := by omega
    positivity
  have a : 0 < A-m := sub_pos.mpr ma
  have b : 0 < 15*A^2-6*A*m+m^2 := by
    nlinarith only [mul_pos (show 0 < 6*A by positivity) a,pow_pos ap 2,pow_nonneg mp.le 2]
  have hi := mul_pos (pow_pos mp 4) b
  constructor <;> nlinarith only [e,low,hi]

def total (g : Grid ℤ) (i j : Fin 3) : ℤ := g i 0 + g 0 j - g 0 0

def input (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  (g i 0 - g 0 0)*(g 0 j - g 0 0)*(total g i j + g 0 0)

def correction (g : Grid ℤ) (i j : Fin 3) : ℤ := total g i j - g i j

private theorem mixed_positive {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    0 < g i l+g k j-g i j-g k l :=
  mixed_difference_pos _ _ _ _ (hg.2.1 i j) (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
    (by linarith only [AxialSearch.rectangle hg i k j l])

private theorem correction_le_outer {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j : Fin 3) : correction g i j ≤ WholeSquareMixedHeight.outer g := by
  have across (k l : Fin 3) (kl : k ≤ l) : correction g k j ≤ correction g l j := by
    rcases lt_or_eq_of_le kl with lt | rfl
    · by_cases hj : (0 : Fin 3) < j
      · have p := mixed_positive hg lt hj
        unfold correction total
        linarith only [p]
      · have h : j=0 := by omega
        simp [h,correction,total]
    · exact le_rfl
  have down (k l : Fin 3) (kl : k ≤ l) : correction g 2 k ≤ correction g 2 l := by
    rcases lt_or_eq_of_le kl with lt | rfl
    · have p := mixed_positive hg (by decide : (0 : Fin 3)<2) lt
      unfold correction total
      linarith only [p]
    · exact le_rfl
  have h := (across i 2 (by omega)).trans (down j 2 (by omega))
  unfold correction total WholeSquareMixedHeight.outer at *
  linarith only [h]

theorem grid_error {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j : Fin 3} (hi : 0 < i) (hj : 0 < j) :
    let A := total g i j
    let C := input g i j
    let m := correction g i j
    let e := A^5*m-numerator A C
    0 < 3*e ∧ 3*e < 5*A^3*m^3 := by
  have mp : 0 < correction g i j := by
    unfold correction total
    linarith only [mixed_positive hg hi hj]
  have ma : correction g i j < total g i j := sub_lt_self _ (hg.2.1 i j)
  have eq : 3*input g i j = 3*(total g i j)^2*correction g i j -
      3*total g i j*(correction g i j)^2 + (correction g i j)^3 := by
    unfold input correction total
    linear_combination hg.2.2.2.2 i j
  exact error_of_identity mp ma eq

/-- One geometric condition gives the exact integer root correction in every
interior cell. Only the first row and first column enter the formula. -/
theorem grid_rounding {g : Grid ℤ} (hg : SortedRootGrid g)
    (narrow : 5*(WholeSquareMixedHeight.outer g)^3 ≤ 3*(g 0 0)^2)
    {i j : Fin 3} (hi : 0 < i) (hj : 0 < j) :
    let A := total g i j
    let C := input g i j
    g i j = A - (numerator A C / A^5 + 1) := by
  let A := total g i j
  let C := input g i j
  let m := correction g i j
  have alo : g 0 0 ≤ A := by
    have gi := (hg.2.2.2.1 0).monotone hi.le
    have gj := (hg.2.2.1 0).monotone hj.le
    dsimp [A,total]
    omega
  have ap : 0 < A := (hg.2.1 0 0).trans_le alo
  have hp : 0 < A^5 := pow_pos ap 5
  have msmall : 5*m^3 ≤ 3*A^2 := by
    have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
    have l := cube.monotone (correction_le_outer hg i j)
    have q := pow_le_pow_left₀ (hg.2.1 0 0).le alo 2
    linarith only [l,q,narrow]
  have h := grid_error hg hi hj
  change 0 < 3*(A^5*m-numerator A C) ∧
    3*(A^5*m-numerator A C) < 5*A^3*m^3 at h
  have up : numerator A C < m*A^5 := by nlinarith only [h.1]
  have lo : (m-1)*A^5 ≤ numerator A C := by
    have b := mul_le_mul_of_nonneg_right msmall (pow_nonneg ap.le 3)
    nlinarith only [b,h.2]
  have aq : numerator A C / A^5 < m := (Int.ediv_lt_iff_lt_mul hp).2 up
  have bq : m-1 ≤ numerator A C / A^5 := (Int.le_ediv_iff_mul_le hp).2 lo
  have q : numerator A C / A^5 + 1 = m := by omega
  change g i j = A - (numerator A C / A^5 + 1)
  rw [q]
  unfold m correction A
  ring

#print axioms error_of_identity
#print axioms grid_error
#print axioms grid_rounding

end OMA.SemiMagicCubes.WholeSquareGridApproximant
