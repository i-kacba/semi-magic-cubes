import Mathlib

/-! Chord algebra and the cubic phase obstruction for a moving Heron cross. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPairMap

/-- The three roots are the abscissae of the intersections of
`y = m*x + b` with `y² = x³ + s²`, counted with multiplicity. -/
theorem chord_shift_product {R : Type*} [CommRing R] {x₁ x₂ x₃ m b s a : R}
    (sum : x₁ + x₂ + x₃ = m^2)
    (pairs : x₁*x₂ + x₁*x₃ + x₂*x₃ = -(2*m*b))
    (prod : x₁*x₂*x₃ = b^2-s^2) (shift : a^2 = s^2) :
    (m*x₁+b-a)*(m*x₂+b-a)*(m*x₃+b-a) = (b-a)^3 := by
  linear_combination m*(b-a)^2*sum + m^2*(b-a)*pairs + m^3*prod + m^3*shift

def cayley {F : Type*} [Field F] (s y : F) : F := (y+s)/(y-s)

/-- On the chord through two arms and the negative of their sum, the
product of the two arm readings is the reading of the sum times a cube. -/
theorem chord_cayley {F : Type*} [Field F] {x₁ x₂ x₃ m b s y : F}
    (sum : x₁ + x₂ + x₃ = m^2)
    (pairs : x₁*x₂ + x₁*x₃ + x₂*x₃ = -(2*m*b))
    (prod : x₁*x₂*x₃ = b^2-s^2) (third : m*x₃+b = -y)
    (hy₁ : y+s ≠ 0) (hy₂ : y-s ≠ 0) :
    cayley s (m*x₁+b) * cayley s (m*x₂+b) = cayley s y * ((b+s)/(b-s))^3 := by
  have h := calc
    cayley s (m*x₁+b) * cayley s (m*x₂+b) * cayley s (m*x₃+b) =
        ((m*x₁+b+s)*(m*x₂+b+s)*(m*x₃+b+s)) /
          ((m*x₁+b-s)*(m*x₂+b-s)*(m*x₃+b-s)) := by
      simp only [cayley, div_mul_div_comm]
    _ = ((b+s)/(b-s))^3 := by
      have numerator := chord_shift_product sum pairs prod (show (-s)^2 = s^2 by ring)
      simp only [sub_neg_eq_add] at numerator
      rw [numerator, chord_shift_product sum pairs prod (rfl : s^2 = s^2), div_pow]
  have opposite : cayley s (-y) = (cayley s y)⁻¹ := by
    unfold cayley
    rw [inv_div, show -y+s = -(y-s) by ring, show -y-s = -(y+s) by ring, neg_div_neg_eq]
  rw [third, opposite] at h
  have readingNonzero : cayley s y ≠ 0 := div_ne_zero hy₁ hy₂
  rw [← div_eq_mul_inv, div_eq_iff readingNonzero] at h
  exact h.trans (mul_comm _ _)

/-- The projective pencil coordinate `(b+s*a)/(b-s*a)` determines `[b:a]`. -/
theorem pencil_coordinate_injective {F : Type*} [Field F] [CharZero F]
    {a b a' b' s : F} (hs : s ≠ 0)
    (same : (b+s*a)*(b'-s*a') = (b'+s*a')*(b-s*a)) : b*a' = b'*a := by
  have h : (2*s)*(b*a'-b'*a) = 0 := by linear_combination -same
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hs))

/-- After the fixed third point has been removed, the two roots
are determined up to exchange by the remaining monic quadratic. -/
theorem pair_of_sum_and_product {F : Type*} [Field F] {x₁ x₂ x₁' x₂' : F}
    (sum : x₁+x₂ = x₁'+x₂') (prod : x₁*x₂ = x₁'*x₂') :
    (x₁ = x₁' ∧ x₂ = x₂') ∨ (x₁ = x₂' ∧ x₂ = x₁') := by
  have h : (x₁-x₁')*(x₁-x₂') = 0 := by linear_combination x₁*sum-prod
  rcases mul_eq_zero.mp h with h | h
  · have eq := sub_eq_zero.mp h
    left
    exact ⟨eq, by linear_combination sum-eq⟩
  · have eq := sub_eq_zero.mp h
    right
    exact ⟨eq, by linear_combination sum-eq⟩

/-- Equal cubes and the same nonzero boundary specialization force equality
in the function field. Apply in the local ring after representing both
pencil coordinates in the chart regular at the vertical chord. -/
theorem cube_eq_of_same_specialization {A k : Type*} [CommRing A] [IsDomain A]
    [Field k] [CharZero k] (res : A →+* k) {u v : A}
    (cubes : u^3 = v^3) (same : res u = res v) (nonzero : res v ≠ 0) : u = v := by
  have h : (u-v)*(u^2+u*v+v^2) = 0 := by linear_combination cubes
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have eval := congrArg res h
    simp only [map_add, map_mul, map_pow, map_zero, same] at eval
    have zero : (3 : k)*(res v)^2 = 0 := by linear_combination eval
    exact ((mul_ne_zero (by norm_num) (pow_ne_zero _ nonzero)) zero).elim

#print axioms chord_shift_product
#print axioms chord_cayley
#print axioms pencil_coordinate_injective
#print axioms pair_of_sum_and_product
#print axioms cube_eq_of_same_specialization

end OMA.SemiMagicCubes.WholeSquareHeronPairMap
