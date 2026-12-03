import Mathlib.Tactic

/-! Integral rows whose first cube gap is an integer multiple of the second. -/
namespace OMA.SemiMagicCubes.IntegralGapMultiple

/-- After multiplying the second gap by three, division by its quadratic
factor leaves a remainder involving the smallest root. -/
theorem remainder_eq {x y h k : ℤ}
    (row : y^3 - x^3 = k * ((y+h)^3 - y^3)) :
    (3*y^2 + 3*y*h + h^2) * (3*k*h - y + h) = h^2*(2*y+h) - 3*x^3 := by
  linear_combination -3 * row

/-- If the positive part of the remainder lies below the divisor, either the
remainder vanishes or its negative is at least one full divisor. -/
theorem small_step {x y h k : ℤ} (hx : 0 ≤ x)
    (row : y^3 - x^3 = k * ((y+h)^3 - y^3))
    (hD : 0 < 3*y^2 + 3*y*h + h^2)
    (hrem : h^2*(2*y+h) < 3*y^2 + 3*y*h + h^2) :
    (3*x^3 = h^2*(2*y+h) ∧ y = 3*k*h+h) ∨
    3*y^2 + 3*y*h + h^2 + h^2*(2*y+h) ≤ 3*x^3 := by
  let D := 3*y^2 + 3*y*h + h^2
  let q := 3*k*h-y+h
  have he : D*q = h^2*(2*y+h)-3*x^3 := remainder_eq row
  have hq : q ≤ 0 := by
    by_contra! pos
    have low : D*1 ≤ D*q := mul_le_mul_of_nonneg_left (by omega) hD.le
    have x3 : 0 ≤ x^3 := pow_nonneg hx _
    dsimp only [D] at he low
    omega
  by_cases zero : q = 0
  · rw [zero, mul_zero] at he
    dsimp only [q] at zero
    exact Or.inl ⟨by omega, by omega⟩
  · have high : D*q ≤ D*(-1) := mul_le_mul_of_nonneg_left (by omega) hD.le
    rw [mul_neg_one] at high
    dsimp only [D] at he high
    exact Or.inr (by omega)

/-- For consecutive last roots the small-remainder hypothesis holds at every
positive middle root. -/
theorem consecutive {x y k : ℤ} (hx : 0 ≤ x) (hy : 0 < y)
    (row : y^3 - x^3 = k * ((y+1)^3 - y^3)) :
    (3*x^3 = 2*y+1 ∧ y = 3*k+1) ∨ 3*y^2+5*y+2 ≤ 3*x^3 := by
  have split := small_step (h := 1) hx row (by positivity)
    (by nlinarith [sq_nonneg y])
  rcases split with ⟨e, hy'⟩ | bound
  · exact Or.inl ⟨by simpa using e, by simpa using hy'⟩
  · exact Or.inr (by linarith only [bound])

/-- Every odd smallest root at least three occurs in the zero-remainder
family with a positive gap multiple. -/
theorem odd_family (m : ℤ) (hm : 0 < m) :
    let x := 2*m+1
    let k := 4*m^3+6*m^2+3*m
    let y := 3*k+1
    0 < k ∧ 0 < x ∧ x < y ∧ 3*x^3 = 2*y+1 ∧ y^3-x^3 = k*((y+1)^3-y^3) := by
  dsimp only
  exact ⟨by positivity, by positivity, by nlinarith [sq_nonneg m, pow_pos hm 3],
    by ring, by ring⟩

/-- A nonconsecutive row with first and total gaps in the ratio 72 : 73. -/
theorem row_72_73 :
    (1648:ℤ)^3-706^3 = 72*57276583 ∧ (1655:ℤ)^3-706^3 = 73*57276583 ∧
    ((1648:ℚ)-706)/(1655-706) = 942/949 := by norm_num

#print axioms remainder_eq
#print axioms small_step
#print axioms consecutive
#print axioms odd_family
#print axioms row_72_73
end OMA.SemiMagicCubes.IntegralGapMultiple
