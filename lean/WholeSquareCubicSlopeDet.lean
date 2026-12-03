import Mathlib

/-! The three projective ordinary slopes, with coefficients summing to
zero. Taking entrywise cubes gives a Vandermonde times a symmetric form. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicSlopeDet

open scoped BigOperators

def coefficient {R : Type*} [Ring R] (m n : Fin 3 → R) (i j : Fin 3) : R :=
  if i = 0 then n j - m j else if i = 1 then -n j else m j

@[simp] theorem coefficient_zero {R : Type*} [Ring R] (m n : Fin 3 → R) (j : Fin 3) :
    coefficient m n 0 j = n j - m j := rfl
@[simp] theorem coefficient_one {R : Type*} [Ring R] (m n : Fin 3 → R) (j : Fin 3) :
    coefficient m n 1 j = -n j := rfl
@[simp] theorem coefficient_two {R : Type*} [Ring R] (m n : Fin 3 → R) (j : Fin 3) :
    coefficient m n 2 j = m j := rfl

theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

def bracket {R : Type*} [Ring R] (m n : Fin 3 → R) (j k : Fin 3) : R :=
  m j*n k - m k*n j

def weight {R : Type*} [Ring R] (m n : Fin 3 → R) : R :=
  n 0*n 1*n 2 - m 0*m 1*m 2 - (n 0-m 0)*(n 1-m 1)*(n 2-m 2)

def score {R : Type*} [Ring R] (m n : Fin 3 → R) : R :=
  bracket m n 0 1 * bracket m n 0 2 * bracket m n 1 2 * weight m n

def columnProduct {R : Type*} [Ring R] (m n : Fin 3 → R) (j : Fin 3) : R :=
  coefficient m n 0 j * coefficient m n 1 j * coefficient m n 2 j

theorem cube_det {R : Type*} [CommRing R] (m n : Fin 3 → R) :
    (Matrix.of (fun i j => (coefficient m n i j)^3)).det = 3*score m n := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, coefficient_zero, coefficient_one, coefficient_two, score, bracket, weight]
  ring

def next (i : Fin 3) : Fin 3 := i + 1
def prev (i : Fin 3) : Fin 3 := i + 2

@[simp] theorem next_zero : next 0 = 1 := rfl
@[simp] theorem next_one : next 1 = 2 := rfl
@[simp] theorem next_two : next 2 = 0 := rfl
@[simp] theorem prev_zero : prev 0 = 2 := rfl
@[simp] theorem prev_one : prev 1 = 0 := rfl
@[simp] theorem prev_two : prev 2 = 1 := rfl

def cubicMinor {R : Type*} [Ring R] (m n : Fin 3 → R) (i j k : Fin 3) : R :=
  (coefficient m n (next i) j * coefficient m n (prev i) k)^3 -
    (coefficient m n (next i) k * coefficient m n (prev i) j)^3

/-- All three ordinary row-complement minors have the same bracket.
After cubing, the extra factor is the corresponding quadratic norm. -/
theorem minor_factor {R : Type*} [CommRing R] (m n : Fin 3 → R) (i j k : Fin 3) :
    let a := coefficient m n (next i) j * coefficient m n (prev i) k
    let b := coefficient m n (next i) k * coefficient m n (prev i) j
    cubicMinor m n i j k = bracket m n j k*(a^2+a*b+b^2) := by
  rcases three_cases i with rfl | rfl | rfl <;> simp [cubicMinor, bracket] <;> ring

/-- Replace a chosen row of the cubic matrix by the product of the
three coefficients and expand along that row. No division in the base
ring is needed. -/
theorem expansion {R : Type*} [CommRing R] (m n : Fin 3 → R) (i : Fin 3) :
    score m n =
      columnProduct m n 0*cubicMinor m n i 1 2 -
      columnProduct m n 1*cubicMinor m n i 0 2 +
      columnProduct m n 2*cubicMinor m n i 0 1 := by
  rcases three_cases i with rfl | rfl | rfl <;> simp [score, weight, bracket, columnProduct, cubicMinor] <;> ring

/-- An arithmetic gain independent of the source of the individual
cubic minor divisibilities. -/
theorem score_dvd {m n : Fin 3 → ℤ} {i : Fin 3} {d e : ℤ}
    (minor : ∀ j k, d ∣ cubicMinor m n i j k)
    (product : ∀ j, e ∣ columnProduct m n j) : d*e ∣ score m n := by
  have f (l j k : Fin 3) : d*e ∣ columnProduct m n l*cubicMinor m n i j k := by
    rw [mul_comm (columnProduct m n l)]
    exact mul_dvd_mul (minor j k) (product l)
  rw [expansion m n i]
  exact dvd_add (dvd_sub (f 0 1 2) (f 1 0 2)) (f 2 0 1)

theorem weight_pos {m n : Fin 3 → ℤ} (mp : ∀ j, 0 < m j) (mn : ∀ j, m j < n j) :
    0 < weight m n := by
  let c (j : Fin 3) := n j-m j
  have cp (j : Fin 3) : 0 < c j := sub_pos.mpr (mn j)
  have ex (j : Fin 3) : n j=m j+c j := by dsimp [c]; ring
  calc
    0 < m 0*m 1*c 2 + m 0*c 1*m 2 + c 0*m 1*m 2 +
        m 0*c 1*c 2 + c 0*m 1*c 2 + c 0*c 1*m 2 := by
      exact add_pos (add_pos (add_pos (add_pos
        (add_pos (mul_pos (mul_pos (mp 0) (mp 1)) (cp 2))
          (mul_pos (mul_pos (mp 0) (cp 1)) (mp 2)))
        (mul_pos (mul_pos (cp 0) (mp 1)) (mp 2)))
        (mul_pos (mul_pos (mp 0) (cp 1)) (cp 2)))
        (mul_pos (mul_pos (cp 0) (mp 1)) (cp 2)))
        (mul_pos (mul_pos (cp 0) (cp 1)) (mp 2))
    _ = _ := by unfold weight; dsimp [c]; ring

theorem score_pos {m n : Fin 3 → ℤ} (mp : ∀ j, 0 < m j) (mn : ∀ j, m j < n j)
    (b01 : 0 < bracket m n 0 1) (b02 : 0 < bracket m n 0 2) (b12 : 0 < bracket m n 1 2) :
    0 < score m n := mul_pos (mul_pos (mul_pos b01 b02) b12) (weight_pos mp mn)

#print axioms cube_det
#print axioms minor_factor
#print axioms expansion
#print axioms score_dvd
#print axioms weight_pos
#print axioms score_pos

end OMA.SemiMagicCubes.WholeSquareCubicSlopeDet
