import WholeSquareHeronFourfoldSurface

/-! Algebra of the pole-boundary branches of a moving Heron cross. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronCrossBoundary

/-- At the first nonzero transverse order of the pole coordinate, both
companion forms vanish. This determines the coefficient of the pole coordinate. -/
theorem transverse_pole_coefficient_zero {F : Type*} [Field F] {v u a b : F}
    (un : u ≠ 0) (vanish : v = 0) (relation : a*v+b*u = 0) : b = 0 := by
  rw [vanish, mul_zero, zero_add] at relation
  exact (mul_eq_zero.mp relation).resolve_right un

/-- In a packet basis the pole and two distinct phase forms are independent. -/
theorem pole_phase_determinant {F : Type*} [Field F] (r s : F) :
    Matrix.det (!![1, 0, 0; 0, 1, r; 0, 1, s] : Matrix (Fin 3) (Fin 3) F) = s-r := by
  simp [Matrix.det_fin_three]

theorem flex_phase_unique {F : Type*} [Field F] {a c r s : F}
    (an : a ≠ 0) (first : c = r*a) (second : c = s*a) : r = s :=
  mul_right_cancel₀ an (first.symm.trans second)

/-- Evaluation of the cross form on two opposite active arms. -/
theorem double_pole_cross_coefficient {F : Type*} [CommRing F] (q a b r s : F) :
    q+a*(-r)+b*(-s) = q-r*a-s*b := by ring

/-- A translated group relation vanishes identically on the origin when
the moving branch of its homogeneous part surjects onto the centre curve. -/
theorem translation_zero_of_surjective_branch {A : Type*} [AddCommGroup A]
    (f : A →+ A) (t : A) (branch : ∀ x, f x = t) : t = 0 := by
  simpa using (branch 0).symm

/-- Two unordered pairs of cubic roots of unity with the same sum agree. -/
theorem cube_root_pair_from_sum {F : Type*} [Field F] [CharZero F] {a b c d : F}
    (ha : a^3 = 1) (hb : b^3 = 1) (hc : c^3 = 1) (hd : d^3 = 1)
    (sum : a+b = c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have nz : a+b ≠ 0 := by
    intro z
    have e : a = -b := by linear_combination z
    rw [e, neg_pow, hb] at ha
    norm_num at ha
  have sumCube : (a+b)^3 = (c+d)^3 := congrArg (fun x : F ↦ x^3) sum
  have zero : 3*(a+b)*(a*b-c*d) = 0 := by
    linear_combination sumCube - ha - hb + hc + hd - 3*c*d*sum
  have prod : a*b = c*d := sub_eq_zero.mp
    ((mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) nz))
  have fact : (a-c)*(a-d) = 0 := by linear_combination a*sum - prod
  rcases mul_eq_zero.mp fact with e | e
  · have eq := sub_eq_zero.mp e
    left
    exact ⟨eq, by linear_combination sum-eq⟩
  · have eq := sub_eq_zero.mp e
    right
    exact ⟨eq, by linear_combination sum-eq⟩

/-- Two complement edges on the same pair of nonzero rotation orbits
determine the starting coefficient. -/
theorem two_complement_cycle {F : Type*} [Field F] {r s x y : F}
    (rn : r ≠ 1) (first : y = 1-x) (close : s*x = 1-r*y) :
    (s-r)*x = 1-r ∧ s ≠ r := by
  have eq : (s-r)*x = 1-r := by linear_combination close-r*first
  refine ⟨eq, ?_⟩
  intro same
  rw [same] at eq
  have : r = 1 := by linear_combination eq
  exact rn this

/-- The nonzero translation in the four-cycle follows from uniqueness
of the sum of two cubic roots of unity. -/
theorem four_complement_constant_nonzero {F : Type*} [Field F] [CharZero F] {r s t : F}
    (hr : r^3=1) (hs : s^3=1) (ht : t^3=1) (rn : r≠1) (sn : s≠1) :
    1-r+r*s-r*s*t ≠ 0 := by
  intro zero
  have sum : 1+r*s = r+r*s*t := by linear_combination zero
  have rs : (r*s)^3=1 := by rw [mul_pow, hr, hs, mul_one]
  have rst : (r*s*t)^3=1 := by rw [mul_pow, rs, ht, mul_one]
  rcases cube_root_pair_from_sum (by simp : (1:F)^3=1) rs hr rst sum with h | h
  · exact rn h.1.symm
  · exact sn (by
      apply mul_left_cancel₀ (show r ≠ 0 by intro e; simp [e] at hr)
      simpa using h.2)

/-- Four complement edges between two arm orbits on each side determine
the starting coefficient by the displayed affine equation. -/
theorem four_complement_cycle {F : Type*} [Field F] [CharZero F]
    {r s t u x y z w : F} (hr : r^3=1) (hs : s^3=1) (ht : t^3=1)
    (rn : r≠1) (sn : s≠1)
    (first : y=1-x) (second : z=1-t*y) (third : w=1-s*z) (close : u*x=1-r*w) :
    (u-r*s*t)*x = 1-r+r*s-r*s*t ∧ u ≠ r*s*t := by
  have eq : (u-r*s*t)*x = 1-r+r*s-r*s*t := by
    linear_combination close-r*third+r*s*second-r*s*t*first
  refine ⟨eq, ?_⟩
  rintro rfl
  exact four_complement_constant_nonzero hr hs ht rn sn (by simpa using eq.symm)

open scoped BigOperators

/-- Summing over the distinct complement values. This is the identity
used for the all-three-phase match on each nonzero arm orbit. -/
theorem sum_complements {F : Type*} [Field F] [DecidableEq F] (s : Finset F) (q : F) :
    (∑ x ∈ s.image (fun z ↦ q-z), x) = (s.card : F)*q - ∑ x ∈ s, x := by
  rw [Finset.sum_image, Finset.sum_sub_distrib]
  · simp [nsmul_eq_mul]
  · intro x _ y _ eq
    exact (sub_right_inj.mp eq)

#print axioms transverse_pole_coefficient_zero
#print axioms pole_phase_determinant
#print axioms flex_phase_unique
#print axioms double_pole_cross_coefficient
#print axioms translation_zero_of_surjective_branch
#print axioms cube_root_pair_from_sum
#print axioms two_complement_cycle
#print axioms four_complement_constant_nonzero
#print axioms four_complement_cycle
#print axioms sum_complements

end OMA.SemiMagicCubes.WholeSquareHeronCrossBoundary
