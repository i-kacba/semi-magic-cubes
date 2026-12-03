import ExclusiveDiagonal3926DescentLocal
import ExclusiveDiagonalPhi

/-! # From `E : y² = x³ + 15704²` to the cover `H : a³ − b³ = 31408 w³`

`ExclusiveDiagonal3926DescentLocal.rational_descent` writes every rational point as
`n•P₁ + t•T + Q` with `Q = O` or `Q = (UV, (U³ + V³)/2)` and `V³ − U³ = 31408`. Clearing
denominators with `ExclusiveDiagonalPhi.exists_primitive'` gives, with no hypothesis:

* `lift_H`: `Q = O` or `Q = φ̂(a : b : w) = (ab/w², (a³ + b³)/(2w³))` for a primitive integer
  point of `H : a³ − b³ = 31408 w³` with `w ≠ 0`.

This is the interface on which the φ-side of the descent starts, as `ExclusiveDiagonalPhi.lift_H`
does for `y² = x³ + 784` and `t³ − v³ = 56 w³`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926DescentCover

open ExclusiveDiagonal3926Descent ExclusiveDiagonal3926DescentLocal

/-- **Lift to the cover.** Every rational point is `n•P₁ + t•T + Q` with `Q = O` or
`Q = φ̂(a : b : w)` for a primitive integer point of `H : a³ − b³ = 31408 w³`, `w ≠ 0`. -/
theorem lift_H (P : E.Point) : ∃ n t : ℕ, ∃ Q : E.Point, P = n • P1 + t • T + Q ∧
    (Q = 0 ∨ ∃ (x y : ℚ) (h : E.Nonsingular x y) (a b w : ℤ), Q = .some x y h ∧
      RectangleQuotientRankDual.Primitive a b w ∧ w ≠ 0 ∧ a ^ 3 - b ^ 3 = 31408 * w ^ 3 ∧
      x = (a * b : ℚ) / w ^ 2 ∧ y = ((a : ℚ) ^ 3 + b ^ 3) / (2 * w ^ 3)) := by
  obtain ⟨n, t, Q, hP, hQ⟩ := rational_descent P
  refine ⟨n, t, Q, hP, ?_⟩
  rcases hQ with h0 | ⟨x, y, h, U, V, hQ, hH, hx, hy⟩
  · exact Or.inl h0
  · right
    obtain ⟨a, b, w, hp, hw, ha, hb⟩ := ExclusiveDiagonalPhi.exists_primitive' V U
    have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
    have hH' : (a : ℚ) ^ 3 - b ^ 3 = 31408 * w ^ 3 := by
      rw [ha, hb, div_pow, div_pow] at hH
      field_simp at hH
      linear_combination hH
    refine ⟨x, y, h, a, b, w, hQ, hp, hw.ne', by exact_mod_cast hH', ?_, ?_⟩
    · rw [hx, ha, hb]
      field_simp
    · rw [hy, ha, hb, div_pow, div_pow]
      field_simp
      ring

end OMA.SemiMagicCubes.ExclusiveDiagonal3926DescentCover

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DescentCover.lift_H
