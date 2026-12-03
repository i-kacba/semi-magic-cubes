import CubeProgressions
import WitnessSearch

/-! The numerical example printed in MathOverflow question 507282, and the obstruction
to making a signed opposite pair positive by an affine change of cube values. -/
namespace OMA.SemiMagicCubes.EulerBrickSourceCheck

def corner (c u v : ℤ) := -c^3 + u^3 + v^3

theorem printed_corners :
    corner 9 1 6 = (-8 : ℤ)^3 ∧ corner 9 8 6 = (-1 : ℤ)^3 ∧
    corner 9 8 (-10) = -1217 ∧ corner 9 1 (-10) = (-12 : ℤ)^3 := by
  decide +kernel

theorem printed_corner_not_cube : ¬ ∃ w : ℚ, (corner 9 8 (-10) : ℚ) = w^3 := by
  apply OMA.WitnessSearch.not_rat_cube_of_zmod (p := 9)
  decide +kernel

/-- The two members of a nonzero opposite pair remain rational cubes under a common
translation only for the zero translation. The rational scale is absorbed into `c`. -/
theorem opposite_pair_shift {c t x y : ℚ} (hc : c ≠ 0)
    (hx : x^3 = t - c^3) (hy : y^3 = t + c^3) : t = 0 := by
  have h : (-x)^3 + y^3 = 2*c^3 := by linear_combination hy - hx
  rcases CubeProgressions.rational_cube_progression.mp h with ⟨_, e⟩ | ⟨z, _⟩
  · rw [← e] at hy
    linarith
  · exact (hc z).elim

theorem no_positive_affine_pair {c k : ℚ} (hc : c ≠ 0) (hk : k ≠ 0) :
    ¬ ∃ t x y : ℚ, 0 < x ∧ 0 < y ∧
      x^3 = t - k^3*c^3 ∧ y^3 = t + k^3*c^3 := by
  rintro ⟨t,x,y,hx,hy,h₁,h₂⟩
  rw [← mul_pow] at h₁ h₂
  have ht := opposite_pair_shift (mul_ne_zero hk hc) h₁ h₂
  have px : 0 < x^3 := by positivity
  have py : 0 < y^3 := by positivity
  linarith

#print axioms printed_corners
#print axioms printed_corner_not_cube
#print axioms opposite_pair_shift
#print axioms no_positive_affine_pair
end OMA.SemiMagicCubes.EulerBrickSourceCheck
