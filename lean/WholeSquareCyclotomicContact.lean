import WholeSquareFibreHeightControl

/-! Primitive cyclotomic contacts, their norm comparisons, and the residue
certificate for the eight-root family. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclotomicContact

def quad {R : Type*} [CommRing R] (X Y : R) := X^2-X*Y+Y^2

theorem quad_positive {X Y : ℚ} (xn : X ≠ 0) : 0 < quad X Y := by
  have x2 : 0 < X^2 := sq_pos_of_ne_zero xn
  unfold quad
  nlinarith only [x2, sq_nonneg Y, sq_nonneg (X-Y)]

theorem eisenstein_norm {R : Type*} [CommRing R] {w : R} (h : w^2+w+1=0) (X Y : R) :
    (X+w*Y)*(X+(-1-w)*Y)=quad X Y := by
  unfold quad
  linear_combination -Y^2*h

theorem gaussian_norm {R : Type*} [CommRing R] (X Y : R) :
    quad (X^2) (Y^2) = (X^2-Y^2)^2+(X*Y)^2 := by
  unfold quad
  ring

theorem real_quadratic_norm {R : Type*} [CommRing R] (X Y : R) :
    quad (X^2) (Y^2) = (X^2+Y^2)^2-3*(X*Y)^2 := by
  unfold quad
  ring

theorem six_power_factor {R : Type*} [CommRing R] (X Y : R) :
    (X^2+Y^2)*quad (X^2) (Y^2) = X^6+Y^6 := by
  unfold quad
  ring

theorem comparison {R : Type*} [CommRing R] (X Y U V : R) :
    (X*V-U*Y)*(X*U-Y*V) = U*V*quad X Y-X*Y*quad U V := by
  unfold quad
  ring

/-- Every common prime power of two cyclotomic readings is accounted for
by their lower-power ratio and product comparisons. -/
theorem comparison_gcd (X Y U V : ℤ) :
    (Int.gcd (quad X Y) (quad U V) : ℤ) ∣ (X*V-U*Y)*(X*U-Y*V) := by
  rw [comparison]
  exact dvd_sub ((Int.gcd_dvd_left _ _).mul_left _) ((Int.gcd_dvd_right _ _).mul_left _)

theorem comparison_unique {K : Type*} [Field K] {x y : K}
    (three : (3 : K) ≠ 0) (hx : quad x 1 = 0) (hy : quad y 1 = 0) :
    (x = y ∨ x*y = 1) ∧ ¬ (x = y ∧ x*y = 1) := by
  have f : (x-y)*(x*y-1) = 0 := by
    simpa [hx, hy] using comparison x (1 : K) y (1 : K)
  refine ⟨?_, ?_⟩
  · exact (mul_eq_zero.mp f).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro ⟨rfl, e⟩
    have x2 : x^2=1 := by simpa [pow_two] using e
    have xx : x=2 := by
      unfold quad at hx
      linear_combination -hx + x2
    apply three
    rw [xx] at e
    linear_combination e

theorem simple_quadratic_contact {K : Type*} [Field K] {x : K}
    (three : (3 : K) ≠ 0) (h : quad x 1 = 0) : 2*x-1 ≠ 0 := by
  intro e
  have disc : 4*quad x 1 = (2*x-1)^2+3 := by unfold quad; ring
  exact three (by simpa [h, e] using disc.symm)

def sextic {R : Type*} [CommRing R] (q x : R) := x^6+(4*q-2)*x^3+1

/-- Outside 2 and 3 a multiple root of the marked sextic forces q to be
zero or one. A primitive cyclotomic contact therefore has good reduction. -/
theorem sextic_separable_at_contact {K : Type*} [Field K] {q x : K}
    (two : (2 : K) ≠ 0) (three : (3 : K) ≠ 0) (qn : q ≠ 0) (q1 : q ≠ 1)
    (root : sextic q x = 0) : 3*x^2*(2*x^3+4*q-2) ≠ 0 := by
  intro derivative
  have xn : x ≠ 0 := by
    rintro rfl
    simp [sextic] at root
  have outer : 3*x^2 ≠ 0 := mul_ne_zero three (pow_ne_zero 2 xn)
  have lin := (mul_eq_zero.mp derivative).resolve_left outer
  have cube : x^3=1-2*q := by
    apply mul_left_cancel₀ two
    linear_combination lin
  have ev : sextic q x = 4*q*(1-q) := by
    unfold sextic
    rw [show x^6=(x^3)^2 by ring, cube]
    ring
  have four : (4 : K) ≠ 0 := by
    rw [show (4 : K)=2*2 by ring]
    exact mul_ne_zero two two
  exact (mul_ne_zero (mul_ne_zero four qn) (sub_ne_zero.mpr q1.symm)) (ev.symm.trans root)

/-- Discriminant of x³+9x²-6d·x+d², before the usual Weierstrass factor 16. -/
theorem elliptic_discriminant {R : Type*} [CommRing R] (d : R) :
    9^2*(-6*d)^2-4*(-6*d)^3-4*9^3*d^2-27*(d^2)^2+18*9*(-6*d)*d^2 =
      -27*d^3*(d+4) := by ring

/-- The j-invariant of the plus quotient divided by 27. -/
def normalizedJ {K : Type*} [Field K] (q : K) := (8*q+1)^3/(q*(1-q)^3)

theorem j_reciprocal {K : Type*} [Field K] {q : K} (qn : q ≠ 0) (q1 : q ≠ 1) :
    normalizedJ q⁻¹ = -(q*(q+8)^3)/(1-q)^3 := by
  have h : 1-q⁻¹ = -(1-q)/q := by
    field_simp [qn]
    ring
  unfold normalizedJ
  rw [h]
  field_simp [qn, sub_ne_zero.mpr q1.symm]
  ring

open WholeSquareFibreHeightControl

/-- The first row and column of the published ellipse supply all six gap polynomials. -/
def axisEdges : Fin 6 → Fin 8 × Fin 8 :=
  ![(3, 0), (4, 0), (4, 3), (2, 0), (6, 0), (6, 2)]

/-- No ellipse root quadratic divides any axial cube-gap polynomial modulo 13. -/
theorem gap_residue_coprime : ∀ (i : Fin 8) (j : Fin 6),
    let a := remCube i (axisEdges j).1
    let b := remCube i (axisEdges j).2
    (a.1-b.1, a.2-b.2) ≠ (0,0) := by
  decide +kernel

/-- Four conjugate levels with no unramified preimage would already
exceed the ramification budget of a rational map of degree d. -/
theorem ramification_budget {d levels loss : ℕ} (dp : 0 < d) (levels4 : 4 ≤ levels)
    (half : d ≤ 2*loss) (budget : levels*loss ≤ 2*d-2) : False := by
  have h := (Nat.mul_le_mul_right loss levels4).trans budget
  omega

theorem two_cube_shift_derivative {R : Type*} [CommRing R] (x : R) :
    (3*x^2)*(3*x^2+3*x+1)-x^3*(6*x+3)=3*x^2*(x+1)^2 := by ring

/-- A sufficiently unbalanced reduced input gives a nontrivial cube class
at every layer. Taking X and Y to be the 3^k-th powers gives the tower form. -/
theorem unbalanced_not_cube {X Y : ℤ} (hx : 1 < X) (hy : 0 < Y) (lt : Y < X)
    (dom : Y^3 ≤ X) : ¬ ∃ c : ℤ, quad (X^6) (Y^6) = c^3 := by
  have x0 : 0 < X := by omega
  have x4 : 1 < X^4 := by
    simpa using pow_lt_pow_left₀ hx (by norm_num : 0 ≤ (1 : ℤ)) (by decide : (4 : ℕ) ≠ 0)
  have y6 : Y^6 ≤ X^2 := by
    calc
      Y^6 = (Y^3)^2 := by ring
      _ ≤ X^2 := pow_le_pow_left₀ (by positivity) dom 2
  let t := Y^6*(X^6-Y^6)
  have tp : 0 < t :=
    mul_pos (pow_pos hy 6) (sub_pos.mpr (pow_lt_pow_left₀ lt hy.le (by decide)))
  have tb : t ≤ (X^4)^2 := by
    calc
      t ≤ Y^6*X^6 := mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hy.le 6))
        (pow_nonneg hy.le 6)
      _ ≤ X^2*X^6 := mul_le_mul_of_nonneg_right y6 (pow_nonneg x0.le 6)
      _ = (X^4)^2 := by ring
  have eq : quad (X^6) (Y^6) = (X^4)^3-t := by
    unfold quad t
    ring
  have gap : 0 < (X^4-1)*(2*X^4-1) :=
    mul_pos (sub_pos.mpr x4) (by linarith)
  have lo : (X^4-1)^3 < quad (X^6) (Y^6) := by
    rw [eq]
    nlinarith only [gap, tb]
  have hi : quad (X^6) (Y^6) < (X^4)^3 := by rw [eq]; linarith only [tp]
  rintro ⟨c, h⟩
  rw [h] at lo hi
  let mono := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have a := mono.lt_iff_lt.mp lo
  have b := mono.lt_iff_lt.mp hi
  omega

#print axioms quad_positive
#print axioms eisenstein_norm
#print axioms gaussian_norm
#print axioms real_quadratic_norm
#print axioms six_power_factor
#print axioms comparison
#print axioms comparison_gcd
#print axioms comparison_unique
#print axioms simple_quadratic_contact
#print axioms sextic_separable_at_contact
#print axioms elliptic_discriminant
#print axioms j_reciprocal
#print axioms gap_residue_coprime
#print axioms ramification_budget
#print axioms two_cube_shift_derivative
#print axioms unbalanced_not_cube

end OMA.SemiMagicCubes.WholeSquareCyclotomicContact
