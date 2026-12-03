import Mathlib

/-! Algebra for the two axial stabilizer tests on the same nine values. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialStabilizers

/-- In the projective tangent space, the two shape motions differ by a radial
term after clearing their two nonzero shape denominators. -/
theorem same_shape_direction {K : Type*} [Field K] (a b p d f : K) :
    (-a*(a+d)+b*(b-d)) +
      (-(p+b)*(p+b+f)+(a-p)*(a-p-f)) = -(2*p+d+f)*(a+b) := by
  ring

/-- One omitted row and one omitted column suffice for disjoint supports
after passing to the projective tangent space. -/
theorem row_column_direct {K : Type*} [Field K] {ι κ : Type*}
    (a u : ι → K) (b v : κ → K) (i₀ : ι) (j₀ : κ) (r : K)
    (hu : u i₀ = 0) (hv : v j₀ = 0) (hp : a i₀+b j₀ ≠ 0)
    (h : ∀ i j, u i-v j = r*(a i+b j)) : r = 0 ∧ u = 0 ∧ v = 0 := by
  have hr : r = 0 := by
    have h₀ := h i₀ j₀
    rw [hu, hv, sub_zero, eq_comm] at h₀
    exact (mul_eq_zero.mp h₀).resolve_right hp
  refine ⟨hr, ?_, ?_⟩
  · funext i
    simpa [hv, hr] using h i j₀
  · funext j
    have h₁ := h i₀ j
    rw [hu, hr, zero_mul] at h₁
    exact (sub_eq_zero.mp h₁).symm

/-- A pure column cannot lie in the whole row-shift space when there are two
zero column coefficients at distinct offsets. -/
theorem two_missing_columns {K : Type*} [Field K] {ι κ : Type*}
    (a u : ι → K) (b v : κ → K) (i₀ : ι) (j k : κ) (r : K)
    (hj : v j = 0) (hk : v k = 0) (hb : b j ≠ b k)
    (h : ∀ i l, u i-v l = r*(a i+b l)) : r = 0 ∧ u = 0 ∧ v = 0 := by
  have hj' := h i₀ j
  have hk' := h i₀ k
  rw [hj, sub_zero] at hj'
  rw [hk, sub_zero] at hk'
  have hdiff : r*(b j-b k) = 0 := by
    linear_combination hk' - hj'
  have hr := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hb)
  refine ⟨hr, ?_, ?_⟩
  · funext i
    simpa [hj, hr] using h i j
  · funext l
    have hui : u i₀ = 0 := by simpa [hr] using hj'
    have hl := h i₀ l
    rw [hui,hr,zero_mul] at hl
    exact (sub_eq_zero.mp hl).symm

/-- A row-character and a column-character with nonconstant coefficients
give two independent constraints in the ambient cell character space. -/
theorem opposed_characters_independent {K : Type*} [Field K] {ι κ : Type*}
    (a : ι → K) (b : κ → K) (i k : ι) (j l : κ) (r s : K)
    (ha : a i ≠ a k) (hb : b j ≠ b l)
    (h : ∀ m n, r*a m+s*b n = 0) : r = 0 ∧ s = 0 := by
  have hr : r*(a i-a k) = 0 := by linear_combination h i j - h k j
  have hs : s*(b j-b l) = 0 := by linear_combination h i j - h i l
  exact ⟨(mul_eq_zero.mp hr).resolve_right (sub_ne_zero.mpr ha),
    (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hb)⟩

theorem phase_degree_budget (r : ℕ) (h : r+2 ≤ 5) : 3^r ≤ 27 := by
  have hr : r ≤ 3 := by omega
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hr

/-- Two independent differences on one axis and one nonconstant weight on
the other give three ambient relations. -/
theorem two_row_differences_and_column {κ : Type*} (b : κ → ZMod 3)
    (j l : κ) (hb : b j ≠ b l) (r s t : ZMod 3)
    (h : ∀ (i : Fin 3) n, r * (![1,2,0] : Fin 3 → ZMod 3) i +
      s * (![0,1,2] : Fin 3 → ZMod 3) i + t*b n = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 := by
  have ht' : t * (b j-b l) = 0 := by
    linear_combination h 0 j - h 0 l
  have ht := (mul_eq_zero.mp ht').resolve_right (sub_ne_zero.mpr hb)
  have hr : r = 0 := by simpa [ht] using h 0 j
  have hs : s*2 = 0 := by simpa [hr, ht] using h 2 j
  exact ⟨hr, (mul_eq_zero.mp hs).resolve_right (by decide), ht⟩

theorem dense_pole_phase_budget (r : ℕ) (h : r+3 ≤ 5) : 3^r ≤ 9 := by
  have hr : r ≤ 2 := by omega
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hr

/-- Numerators of the derivatives of the three transposed profile coordinates,
in row order, have signs (+,-,+) on the strict chamber. -/
theorem transposed_profile_signs {x y z : ℝ} (hz : 0 < z)
    (hzy : z < y) (hyx : y < x) (hx : x < 1) :
    0 < (1-z)*(y-z) ∧ (1-z)*(x-1) < 0 ∧ 0 < (x-y)*(1-x) ∧
      0 < y-z ∧ (-1 : ℝ) < 0 ∧ 0 < x-y ∧
      0 < z*(y-z) ∧ -z*x < 0 ∧ 0 < x*(x-y) := by
  have hz1 : 0 < 1-z := by linarith
  have hx0 : 0 < x := by linarith
  have hyz := sub_pos.mpr hzy
  have hxy := sub_pos.mpr hyx
  exact ⟨mul_pos hz1 hyz, mul_neg_of_pos_of_neg hz1 (sub_neg.mpr hx),
    mul_pos hxy (sub_pos.mpr hx), hyz, by norm_num, hxy, mul_pos hz hyz,
    mul_neg_of_neg_of_pos (neg_neg_of_pos hz) hx0, mul_pos hx0 hxy⟩

theorem profile_shape_complement {K : Type*} [Field K] {x y z t : K}
    (hxz : x-z ≠ 0) (hyt : y-t ≠ 0) :
    let a := (x-y)/(x-z)
    1-a*(z-t)/(y-t) = (1-a)*(x-t)/(y-t) := by
  dsimp only
  field_simp [hxz,hyt]
  ring

theorem mixed_form_cube {K : Type*} [Field K] {a x y z t : K}
    (ha : a ≠ 0) (ha1 : 1-a ≠ 0) (hxt : x-t ≠ 0)
    (hyt : y-t ≠ 0) (hzt : z-t ≠ 0) :
    (a*(z-y)/(y-t)^2)^3 * (t*(1-t))^2 /
        (a*(1-a)*(z-t)*(x-t)/(y-t)^2)^2 =
      (a*(z-y)^3/(1-a)^2) *
        (t*(1-t)/((x-t)*(y-t)*(z-t)))^2 := by
  field_simp [ha,ha1,hxt,hyt,hzt]

theorem shape_polynomial_degree_budget (numerator denominator : ℕ)
    (hn : numerator ≤ 2) (hd : denominator ≤ 3) :
    max (2*numerator) (2*denominator) ≤ 6 := by omega

theorem common_phase_mixed_wedges {K : Type*} [Field K] {z : K}
    (hz : z^3 = 1) (a b : ℕ) (hab : a+b = 3) : z^a*z^b = 1 := by
  rw [← pow_add,hab,hz]

#print axioms same_shape_direction
#print axioms row_column_direct
#print axioms two_missing_columns
#print axioms opposed_characters_independent
#print axioms phase_degree_budget
#print axioms two_row_differences_and_column
#print axioms dense_pole_phase_budget
#print axioms transposed_profile_signs
#print axioms profile_shape_complement
#print axioms mixed_form_cube
#print axioms shape_polynomial_degree_budget
#print axioms common_phase_mixed_wedges

end OMA.SemiMagicCubes.WholeSquareBiaxialStabilizers
