import Mathlib

/-! Numerical and field algebra for the fibre square over an omitted-row curve. -/
namespace OMA.SemiMagicCubes.WholeSquareRationalRowDivisors

/-- In the tame cubic Riemann–Hurwitz formula, a nonconstant map to an
elliptic curve makes the source genus positive and forces three marks. -/
theorem cubic_branch_minimum (genus marks : ℤ) (hgenus : 1 ≤ genus)
    (hurwitz : 2*genus-2 = -6+2*marks) : 3 ≤ marks := by omega

theorem marks_from_common_part {P : Type*} [DecidableEq P]
    (common gap : Finset P) (special : P) (hc : gap ⊆ insert special common)
    (hgap : 3 ≤ gap.card) : 2 ≤ common.card := by
  have hl := Finset.card_le_card hc
  have hu := Finset.card_insert_le (s := common) (a := special)
  omega

theorem add_orders {g h : ℤ} (hg : 3 ∣ g) (hh : 3 ∣ h) : 3 ∣ g+h :=
  dvd_add hg hh

/-- The marked root scale has degree `n` and both full gaps have degree `3n`. -/
theorem degree_two_common_factor (n g : ℤ) (h : g+2 = 3*n) : ¬ 3 ∣ g := by omega

theorem base_budget (m N : ℤ) (hm : 1 ≤ m) (hN : 0 ≤ N)
    (one : m = 1 → 2 ≤ N) (two : m = 2 → 1 ≤ N) :
    m ≤ 3*m-6+2*N := by omega

theorem log_class (m : ℚ) :
    (3*(1/2 : ℚ)+2/3-2 = 1/6) ∧ -2-2*m+2*(3*m/2) = m-2 := by
  constructor
  · norm_num
  · ring

theorem volume_floor (m : ℚ) :
    3^6 * (6*m) / 6^3 = 81*m/4 := by ring

/-- At a collision, either regular coordinate with the larger order absorbs
the sum of the two half-weighted branches. -/
theorem collision_weight (a b : ℚ) : (a+b)/2 ≤ max a b := by
  linarith [le_max_left a b, le_max_right a b]

theorem twisted_vertical (r u : ℤ) (hr : r = 1 ∨ r = 3) (hu : 1 ≤ u)
    (hunram : r = 1 → 3 ∣ u) : 3 ≤ r*u := by
  rcases hr with h | h
  · have := hunram h
    rw [h, one_mul]
    omega
  · rw [h]
    omega

/-- Over simultaneous infinity no residue assertion about the common gap is needed. -/
theorem twisted_double_infinity (r u v w : ℤ) (hr : r = 1 ∨ r = 3)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    3 ≤ r*(u+v+w) := by
  rcases hr with h | h <;> rw [h] <;> omega

theorem constant_pair_shape {K : Type*} [Field K] {a b c x y z : K}
    (hx : x ≠ 0) (hy : y = a*x) (hz : z = b*x)
    (hc : a^3-1 ≠ 0) (hl : c = (z^3-x^3)/(y^3-x^3)) :
    c = (b^3-1)/(a^3-1) := by
  have hy' : y^3-x^3 = (a^3-1)*x^3 := by rw [hy]; ring
  have hz' : z^3-x^3 = (b^3-1)*x^3 := by rw [hz]; ring
  rw [hl, hy', hz']
  field_simp [hx, hc]

/-- After one gap is made a cube and used for the scale, the two retained
first pairs live on the same elliptic curve. The fibre in the two remaining
roots is a single plane cubic. -/
theorem one_gap_fibration {K : Type*} [Field K] {u x y z a b c : K}
    (hu : u ≠ 0) (hy : y^3-x^3 = u^3) (hb : b^3-a^3 = u^3)
    (hc : c^3-z^3 = a^3-x^3) :
    (y/u)^3-(x/u)^3 = 1 ∧ (b/u)^3-(a/u)^3 = 1 ∧
      (c/u)^3-(z/u)^3 = (a/u)^3-(x/u)^3 := by
  have hu3 : u^3 ≠ 0 := pow_ne_zero _ hu
  simp only [div_pow]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hu3]
  · linear_combination hy
  · linear_combination hb
  · linear_combination hc

#print axioms cubic_branch_minimum
#print axioms marks_from_common_part
#print axioms add_orders
#print axioms degree_two_common_factor
#print axioms base_budget
#print axioms log_class
#print axioms volume_floor
#print axioms collision_weight
#print axioms twisted_vertical
#print axioms twisted_double_infinity
#print axioms constant_pair_shape
#print axioms one_gap_fibration

end OMA.SemiMagicCubes.WholeSquareRationalRowDivisors
