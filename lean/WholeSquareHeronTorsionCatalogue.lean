import WholeSquareHeronOffsetDescent
import WholeSquareHeronBoundaryDegree
import WholeSquareMordellSquareTorsion
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Norm.Basic

/-! Rational descent and an integer slope degree bound for the torsion offsets. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronTorsionCatalogue

theorem torsion_offset_full_intersection {intersection : ℕ} (rank : intersection+0 = 2) :
    intersection = 2 := by omega

theorem split_conjugate_relation {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {a b : F} {u v : M} (different : a ≠ b) (one : u+a • v = 0) (two : u+b • v = 0) :
    u = 0 ∧ v = 0 := by
  have same : a • v = b • v := add_left_cancel (one.trans two.symm)
  have vz : v = 0 := by
    by_contra hn
    exact different (WholeSquareHeronOffsetDescent.scalar_stabilizer hn same)
  exact ⟨by simpa [vz] using one, vz⟩

open ExclusiveDiagonalMW (curve)

open WeierstrassCurve.Affine in
/-- The rational twist with parameter `-4` has the affine point `(4,0)` of order two. -/
theorem minus_four_two_torsion :
    ∃ h : (curve (-64 : ℚ)).toAffine.Nonsingular 4 0,
      addOrderOf (Point.some 4 0 h) = 2 := by
  have h : (curve (-64 : ℚ)).toAffine.Nonsingular 4 0 := by
    norm_num [nonsingular_iff, equation_iff, curve]
  refine ⟨h, ?_⟩
  let P := Point.some 4 0 h
  have kill : (2 : ℕ) • P = 0 := by
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq (by simp [curve, negY])
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
  have ne : addOrderOf P ≠ 1 := fun e ↦
    Point.some_ne_zero h (AddMonoid.addOrderOf_eq_one_iff.mp e)
  have upper := Nat.le_of_dvd (by decide : 0 < 2) dvd
  have nz : addOrderOf P ≠ 0 := by
    intro e
    rw [e] at dvd
    norm_num at dvd
  change addOrderOf P = 2
  omega

/-- After normalization of the rational two-torsion point on the `-4` twist,
some actual Galois automorphism over the third cyclotomic field moves its abscissa. -/
theorem minus_four_normalized_moves {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [IsCyclotomicExtension {3} ℚ K] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {δ : L} (root : δ ^ 6 = -4) :
    let x := 4 / δ ^ 2
    x ^ 3 = -16 ∧ ∃ σ : L ≃ₐ[K] L, σ x ≠ x := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  dsimp only
  set x : L := 4 / δ ^ 2
  have cube : x ^ 3 = -16 := by
    change (4 / δ ^ 2) ^ 3 = (-16 : L)
    rw [div_pow, ← pow_mul, show 2 * 3 = 6 by decide, root]
    norm_num
  refine ⟨cube, ?_⟩
  by_contra! fix
  have inv : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
    fun σ ↦ fix σ.1
  rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup] at inv
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp inv
  have acube : a ^ 3 = algebraMap ℚ K (-16) := by
    apply (algebraMap K L).injective
    simp only [map_pow, ha, map_neg, map_ofNat]
    exact cube
  have dim : Module.finrank ℚ K = 2 :=
    (IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))).trans
      (by decide)
  have ncube := congrArg (Algebra.norm ℚ) acube
  rw [map_pow, Algebra.norm_algebraMap, dim] at ncube
  have val := congrArg (padicValRat 2) ncube
  have two : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (-16 : ℚ) = -(2:ℚ)^4 by norm_num] at val
  rw [padicValRat.pow, padicValRat.pow, padicValRat.neg, padicValRat.pow, two] at val
  omega

/-- The rational torsion bound applies to each signed sextic twist. -/
theorem raw_torsion_killed_by_six {d : ℚ} (dn : d ≠ 0)
    {P : (curve (16*d)).toAffine.Point} (tor : IsOfFinAddOrder P) : (6 : ℕ) • P = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (WholeSquareMordellSquareTorsion.short_torsion_order_dvd_six
      (mul_ne_zero (by norm_num) dn) tor)

/-- The raw two-torsion equation is equivalent to membership in the cube
class of four. -/
theorem rational_two_cube_class (d : ℚ) :
    (∃ x : ℚ, x ^ 3 = -16 * d) ↔ ∃ a : ℚ, d = 4 * a ^ 3 := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨-x/4, by linear_combination h/16⟩
  · rintro ⟨a, rfl⟩
    exact ⟨-4*a, by ring⟩

/-- An affine nonflex solution of the three-division polynomial forces
the signed sextic class of `-27`. -/
theorem rational_nonflex_three_class {d x y : ℚ} (xn : x ≠ 0)
    (curve : y ^ 2 = x ^ 3 + 16*d) (division : x ^ 3 = -64*d) :
    d = -27 * (y/(3*x))^6 := by
  have eq : (y/(3*x))^2 = x/12 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) xn))]
    linear_combination curve + division/4
  rw [show (6:ℕ) = 2*3 by decide, pow_mul, eq]
  linear_combination division/64

/-- A twist supporting both rational two-torsion and flex torsion has
the sextic class of four. -/
theorem rational_cube_and_square_class {d a b : ℚ} (bn : b ≠ 0)
    (square : d = a ^ 2) (cube : d = 4*b ^ 3) : d = 4*(a/(2*b))^6 := by
  have eq : (a/(2*b))^2 = b := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) bn))]
    linear_combination cube - square
  rw [show (6:ℕ) = 2*3 by decide, pow_mul, eq, ← cube]

/-- Count the flex tuples and the three binary tuples with any nonzero entry,
omitting repeated copies of the zero tuple. -/
theorem offset_menu_count : 3^7 + 3*(2^7-1) = (2568 : ℕ) := by decide

theorem rational_flex_square {d y : ℚ} (yn : y ≠ 0) (curve : y^2 = 16*d) :
    0 < d ∧ d = (y/4)^2 := by
  refine ⟨by nlinarith only [curve,sq_pos_of_ne_zero yn], ?_⟩
  linarith only [curve]

def degreeForm {F : Type*} [CommRing F] (a b c u v : F) :=
  a*u^2+2*b*u*v+c*v^2

def degreePair {F : Type*} [CommRing F] (a b c u v r s : F) :=
  a*u*r+b*(u*s+v*r)+c*v*s

theorem binary_gram {F : Type*} [CommRing F] (a b c u v r s : F) :
    degreeForm a b c u v * degreeForm a b c r s - (degreePair a b c u v r s)^2 =
      (a*c-b^2)*(u*s-v*r)^2 := by
  unfold degreeForm degreePair
  ring

/-- A Gauss-reduced degree form with minimum at least two has determinant at least three. -/
theorem reduced_degree_det {a b c : ℚ} (amin : 2 ≤ a) (cmin : a ≤ c)
    (reduced : b^2 ≤ a^2/4) : 3 ≤ a*c-b^2 := by
  nlinarith only [reduced, mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr cmin),
    mul_nonneg (show 0 ≤ a+2 by linarith) (sub_nonneg.mpr amin)]

theorem plucker_square_le {a b c u v r s : ℚ} (det : 3 ≤ a*c-b^2) :
    12*(u*s-v*r)^2 ≤ (degreeForm a b c u v + degreeForm a b c r s)^2 := by
  have gram := binary_gram a b c u v r s
  have identity :
      (degreeForm a b c u v + degreeForm a b c r s)^2 - 12*(u*s-v*r)^2 =
        (degreeForm a b c u v - degreeForm a b c r s)^2+
        4*(degreePair a b c u v r s)^2+4*(a*c-b^2-3)*(u*s-v*r)^2 := by
    linear_combination 4*gram
  have hn := mul_nonneg (sub_nonneg.mpr det) (sq_nonneg (u*s-v*r))
  nlinarith only [identity, hn, sq_nonneg (degreeForm a b c u v-degreeForm a b c r s),
    sq_nonneg (degreePair a b c u v r s)]

theorem low_genus_plucker_cap {p : ℤ} {hd : ℕ} (degree : hd ≤ 82056)
    (budget : 12*p^2 ≤ (4*(hd:ℤ))^2) : |p| ≤ 94750 := by
  have d : 4*(hd:ℤ) ≤ 328224 := by
    exact_mod_cast (show 4*hd ≤ 328224 by omega)
  have upper := pow_le_pow_left₀ (show 0 ≤ 4*(hd:ℤ) by positivity) d 2
  by_contra! contra
  have low : (94751:ℤ) ≤ |p| := by omega
  have lower := pow_le_pow_left₀ (show 0 ≤ (94751:ℤ) by decide) low 2
  rw [sq_abs] at lower
  norm_num at lower upper
  omega

theorem boundary_plucker_cap {p : ℤ} {h d R n : ℕ}
    (orders : (h = 2 ∧ R ≤ 18) ∨ (h = 3 ∧ R ≤ 54) ∨ (h = 6 ∧ R ≤ 78))
    (contact : 12*h*d ≤ 54+810*R+6*n) (torsion : n ≤ 36*(3*1422))
    (budget : 12*p^2 ≤ (4*((h*d:ℕ):ℤ))^2) : |p| ≤ 94750 := by
  have root := WholeSquareHeronBoundaryDegree.numerical_root_degrees contact torsion
  apply low_genus_plucker_cap (hd := h*d) _ budget
  rcases orders with ⟨eq, g⟩ | ⟨eq, g⟩ | ⟨eq, g⟩
  · have bound := root.1 eq g
    rw [eq]
    omega
  · have bound := root.2.1 eq g
    rw [eq]
    omega
  · have bound := root.2.2 eq g
    rw [eq]
    omega

#print axioms torsion_offset_full_intersection
#print axioms split_conjugate_relation
#print axioms minus_four_two_torsion
#print axioms minus_four_normalized_moves
#print axioms raw_torsion_killed_by_six
#print axioms rational_two_cube_class
#print axioms rational_nonflex_three_class
#print axioms rational_cube_and_square_class
#print axioms offset_menu_count
#print axioms rational_flex_square
#print axioms binary_gram
#print axioms reduced_degree_det
#print axioms plucker_square_le
#print axioms low_genus_plucker_cap
#print axioms boundary_plucker_cap

end OMA.SemiMagicCubes.WholeSquareHeronTorsionCatalogue
