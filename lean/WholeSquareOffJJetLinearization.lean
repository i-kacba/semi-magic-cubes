import WholeSquareOffJGeneric

/-! The leading coefficient of each triangular step in the corrected jets. -/

namespace OMA.SemiMagicCubes.OffJ

namespace Jet

def shift {R : Type*} [CommRing R] (a : Jet R) (k : Fin 3) (v : R) : Jet R :=
  ⟨a.c0, a.c1 + (if k = 0 then v else 0), a.c2 + (if k = 1 then v else 0),
    a.c3 + (if k = 2 then v else 0)⟩

def positiveCoeff {R : Type*} (a : Jet R) (k : Fin 3) : R :=
  ![a.c1, a.c2, a.c3] k

def derivativeCoeff {R : Type*} (a : Jet R) (k : Fin 3) : R :=
  ![a.c0, a.c1, a.c2] k

section Coefficients

variable {R : Type*} [CommRing R] (a b : Jet R)

@[simp] private theorem add0 : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private theorem add1 : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private theorem add2 : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private theorem add3 : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] private theorem mul0 : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private theorem mul1 : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] private theorem mul2 : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] private theorem mul3 : (a * b).c3 =
    a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl

end Coefficients

theorem cube_shift {R : Type*} [CommRing R] (a : Jet R) (k : Fin 3) (v : R) :
    ((a.shift k v).cube).positiveCoeff k =
      a.cube.positiveCoeff k + 3 * a.c0 ^ 2 * v := by
  fin_cases k <;> simp [shift, positiveCoeff, cube] <;> ring

theorem line_shift {R : Type*} [CommRing R] (a b c t z : Jet R) (k : Fin 3) (u v : R) :
    (a * t.shift k u + b + c * z.shift k v).positiveCoeff k =
      (a * t + b + c * z).positiveCoeff k + a.c0 * u + c.c0 * v := by
  fin_cases k <;> simp [shift, positiveCoeff] <;> ring

theorem fermat_shift {R : Type*} [CommRing R] (t z : Jet R) (k : Fin 3) (u v : R) :
    ((t.shift k u).cube + constant 1 + (z.shift k v).cube).positiveCoeff k =
      (t.cube + constant 1 + z.cube).positiveCoeff k + 3 * t.c0 ^ 2 * u + 3 * z.c0 ^ 2 * v := by
  fin_cases k <;> simp [shift, positiveCoeff, cube, constant] <;> ring

/-- In the coefficient of h^(k-1), changing z in degree k cannot affect the
    integrand, and changing the log contributes k times its degree-k increment. -/
theorem log_shift {R : Type*} [CommRing R] (z ell : Jet R) (k : Fin 3) (u v : R) :
    (z.shift k u * z.shift k u * (ell.shift k v).derivative).derivativeCoeff k =
      (z * z * ell.derivative).derivativeCoeff k + ((k.val + 1 : ℕ) : R) * z.c0 ^ 2 * v := by
  fin_cases k <;> simp [shift, derivativeCoeff, derivative] <;> ring

end Jet

theorem line_jacobian_det {R : Type*} [CommRing R] (a c t z : R) :
    (!![a, c; 3 * t ^ 2, 3 * z ^ 2] : Matrix (Fin 2) (Fin 2) R).det =
      3 * (a * z ^ 2 - c * t ^ 2) := by
  rw [Matrix.det_fin_two]
  simp
  ring

#print axioms Jet.cube_shift
#print axioms Jet.line_shift
#print axioms Jet.fermat_shift
#print axioms Jet.log_shift
#print axioms line_jacobian_det

end OMA.SemiMagicCubes.OffJ
