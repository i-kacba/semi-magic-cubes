import WholeSquareAxialHeightBridge

/-! A necessary width bound for a divisible starting mark, with any cube-part scale. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantDivisibility

open WholeSquareAxialHeightBridge
open ThreeRationalTranslates (CubeFree)

/-- A positive integral pair on the raw gap gives a doubled mark on the reduced twist
only if the raw gap's cube part pays this height bound. -/
theorem doubled_start_gap_width {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    {x y : ℤ} (xp : 0 < x) (xy : x < y) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3)
    {Q : Point d} (eq : scaledMark dp mp gap = Q+Q) :
    (d:ℝ)^8 < 2^8 * 6^6 * ((y:ℝ)^3-(x:ℝ)^3)^3 := by
  let P := scaledMark dp mp gap
  let D := (y:ℝ)^3-(x:ℝ)^3
  have dn : (d:ℚ) ≠ 0 := by positivity
  have Qn : Q ≠ 0 := by
    intro hz
    rw [hz, zero_add] at eq
    simp [scaledMark, marked] at eq
  have lo : (d:ℝ) ≤ 2*(H Q)^3 :=
    cube_free_H (m := 1) dp (by decide) df (by norm_num) Qn
  have hi := scaled_mark_height dp mp gap xp xy
  have s : H P^2 < D := by simpa [P, D] using hi
  have hQ : H Q^4 ≤ 6*H P := by simpa [P, eq] using (H_double dn Q).1
  have q0 : 0 ≤ H Q := zero_le_one.trans (H_ge_one Q)
  have hp := pow_lt_pow_left₀ s (sq_nonneg _) (show (3:ℕ) ≠ 0 by decide)
  change (d:ℝ)^8 < 2^8 * 6^6 * D^3
  calc
    _ ≤ (2*(H Q)^3)^8 := pow_le_pow_left₀ (by positivity) lo 8
    _ = 2^8 * (H Q^4)^6 := by ring
    _ ≤ 2^8 * (6*H P)^6 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg q0 _) hQ _) (by norm_num)
    _ = 2^8 * 6^6 * (H P^2)^3 := by ring
    _ < _ := mul_lt_mul_of_pos_left hp (by norm_num)

#print axioms doubled_start_gap_width

end OMA.SemiMagicCubes.WholeSquareAxialLogDeterminantDivisibility
