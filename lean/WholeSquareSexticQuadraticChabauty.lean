import Mathlib

/-! Linear algebra for the standard `S₃` representation in the shifted sextic isogeny.
The geometric isogeny, Néron–Severi comparison and Chabauty–Kim theory are
used in the accompanying note. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticQuadraticChabauty

open scoped Matrix

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℚ

def entries (a b c d : ℚ) : Mat₂ := !![a, b; c, d]

def gram : Mat₂ := entries 1 0 0 3
def rotation : Mat₂ := entries (-1/2) (-3/2) (1/2) (-1/2)
def reflection : Mat₂ := entries (-1) 0 0 1
def skew : Mat₂ := entries 0 (-3) 1 0

private theorem entries_self (M : Mat₂) :
    entries (M 0 0) (M 0 1) (M 1 0) (M 1 1) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem selfAdjoint_iff (a b c d : ℚ) :
    (entries a b c d)ᵀ * gram = gram * entries a b c d ↔ b = 3*c := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Mat₂ => M 0 1) h
    simp [entries, gram, Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith
  · intro h
    subst b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entries, gram, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem skewAdjoint_iff (a b c d : ℚ) :
    (entries a b c d)ᵀ * gram = -(gram * entries a b c d) ↔
      a = 0 ∧ b = -3*c ∧ d = 0 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Mat₂ => M 0 0) h
    have h01 := congrArg (fun M : Mat₂ => M 0 1) h
    have h11 := congrArg (fun M : Mat₂ => M 1 1) h
    simp [entries, gram, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entries, gram, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem commute_rotation (a b c d : ℚ) :
    entries a b c d * rotation = rotation * entries a b c d ↔
      b = -3*c ∧ d = a := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Mat₂ => M 0 0) h
    have h01 := congrArg (fun M : Mat₂ => M 0 1) h
    simp [entries, rotation, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entries, rotation, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem commute_reflection (a b c d : ℚ) :
    entries a b c d * reflection = reflection * entries a b c d ↔ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Mat₂ => M 0 1) h
    have h10 := congrArg (fun M : Mat₂ => M 1 0) h
    simp [entries, reflection, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [entries, reflection, Matrix.mul_apply, Fin.sum_univ_two]

theorem skew_reflection : skew * reflection = -(reflection * skew) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [entries, skew, reflection, Matrix.mul_apply, Fin.sum_univ_two]

theorem skew_square : skew * skew = (-3 : ℚ) • (1 : Mat₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [entries, skew, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The conjugation representation on trace-free self-adjoint matrices. -/
def traceFree (x y : ℚ) : Mat₂ := entries (3*y) (3*x) x (-3*y)

theorem traceFree_normal_form (M : Mat₂)
    (h : Mᵀ * gram = gram * M) (htr : M 0 0 + M 1 1 = 0) :
    ∃! q : ℚ × ℚ, M = traceFree q.1 q.2 := by
  have hbc : M 0 1 = 3*M 1 0 := by
    apply (selfAdjoint_iff (M 0 0) (M 0 1) (M 1 0) (M 1 1)).mp
    rwa [entries_self]
  refine ⟨(M 1 0, M 0 0 / 3), ?_, ?_⟩
  · change M = traceFree (M 1 0) (M 0 0 / 3)
    calc
      M = entries (M 0 0) (M 0 1) (M 1 0) (M 1 1) := (entries_self M).symm
      _ = _ := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [entries, traceFree, hbc] <;> linarith
  · intro ⟨x, y⟩ hxy
    change M = traceFree x y at hxy
    have hp := congrArg (fun A : Mat₂ => A 1 0) hxy
    have hq := congrArg (fun A : Mat₂ => A 0 0) hxy
    simp [traceFree, entries] at hp hq
    exact Prod.ext hp.symm (by linarith)

theorem traceFree_rotation (x y : ℚ) :
    rotation * traceFree x y = traceFree ((-x-3*y)/2) ((x-y)/2) * rotation := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entries, rotation, traceFree, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem traceFree_reflection (x y : ℚ) :
    reflection * traceFree x y = traceFree (-x) y * reflection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entries, reflection, traceFree, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by the two generators fixes a bilinear form only up to the
single coefficient of the invariant Gram matrix. -/
theorem invariant_pairing (a b c d : ℚ)
    (hR : rotationᵀ * entries a b c d * rotation = entries a b c d)
    (hS : reflectionᵀ * entries a b c d * reflection = entries a b c d) :
    b = 0 ∧ c = 0 ∧ d = 3*a := by
  have h01 := congrArg (fun M : Mat₂ => M 0 1) hS
  have h10 := congrArg (fun M : Mat₂ => M 1 0) hS
  simp [entries, reflection, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hb : b = 0 := by linarith
  have hc : c = 0 := by linarith
  refine ⟨hb, hc, ?_⟩
  have h00 := congrArg (fun M : Mat₂ => M 0 0) hR
  simp [entries, rotation, Matrix.mul_apply, Fin.sum_univ_two, hb, hc] at h00
  linarith

/-- The rational invariant CM algebra has generator `η N`. Here the scalar
`η` may live in a field extension. -/
theorem cm_involution {K : Type*} [Field K] [CharZero K] (η : K) (hη : η^2 = -3) :
    ((η / 3) • (!![0, -3; 1, 0] : Matrix (Fin 2) (Fin 2) K)) ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination hη / (-3 : K)

/-- The positive dimension gap for the two-dimensional Artin–Tate centre. -/
theorem artin_tate_dimension_gap (r : ℕ) (hr : r ≤ 2) : r + 1 < 2 + 2 := by omega

/-- Dimensions through weight two for two weight-one coordinates and the
two-dimensional local centre versus at most one global central coordinate. -/
theorem weight_two_gap (r : ℕ) (hr : r ≤ 2) :
    1 + r + (r * (r + 1) / 2 + 1) < 1 + 2 + (3 + 2) := by interval_cases r <;> decide

/-- At CM rank three the two weight filtrations give a strict
comparison at weight nine. For each `j`, count monomials with `j`
central factors and at most `9 - 2 * j` weight-one factors. -/
theorem cm_weight_nine_counts :
    ((Finset.range 5).sum fun j => Nat.choose (12 - 2*j) 3) = 420 ∧
      ((Finset.range 5).sum fun j => Nat.choose (j+2) 2 * Nat.choose (11-2*j) 2) = 434 := by
  decide

/-- Cancellation of the crossing cube-root in any multiplicative character. -/
theorem crossing_character {G A : Type*} [CommGroup G] [CommGroup A]
    (χ : G →* A) (z dh dv : G) :
    χ ((z / dh)^3) / χ ((z / dv)^3) = χ (dv / dh)^3 := by
  have h : (z / dh) / (z / dv) = dv / dh := by
    calc
      (z / dh) / (z / dv) = (z * z⁻¹) * (dv * dh⁻¹) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
        ac_rfl
      _ = dv / dh := by simp [div_eq_mul_inv]
  rw [← map_div, ← div_pow, h, map_pow]

#print axioms selfAdjoint_iff
#print axioms skewAdjoint_iff
#print axioms commute_rotation
#print axioms commute_reflection
#print axioms skew_reflection
#print axioms skew_square
#print axioms traceFree_normal_form
#print axioms traceFree_rotation
#print axioms traceFree_reflection
#print axioms invariant_pairing
#print axioms cm_involution
#print axioms artin_tate_dimension_gap
#print axioms weight_two_gap
#print axioms cm_weight_nine_counts
#print axioms crossing_character

end OMA.SemiMagicCubes.WholeSquareSexticQuadraticChabauty
