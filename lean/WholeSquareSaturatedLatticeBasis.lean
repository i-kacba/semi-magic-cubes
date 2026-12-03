import WholeSquareSaturatedLatticeCertificate

/-! Integral weighted-basis exchange for the nine rectangle forms. -/

namespace OMA.SemiMagicCubes.WholeSquareSaturatedLattice

open WholeSquareMixedLattice Matrix
open scoped BigOperators Matrix

def inverse (B : Rows) : Mat := fun j i => dual B i j

private theorem inverse_eq (B : Rows) : inverse B = determinant B • (matrix B).adjugate := by
  ext j i
  simp [inverse, dual, cof_eq, Matrix.smul_apply]

theorem mul_inverse {B : Rows} (h : Good B) : matrix B * inverse B = 1 := by
  rw [inverse_eq, Matrix.mul_smul, Matrix.mul_adjugate, ← determinant_eq, smul_smul]
  rcases h with d | d <;> simp [d]

theorem inverse_mul {B : Rows} (h : Good B) : inverse B * matrix B = 1 := by
  rw [inverse_eq, Matrix.smul_mul, Matrix.adjugate_mul, ← determinant_eq, smul_smul]
  rcases h with d | d <;> simp [d]

theorem form_dual {B : Rows} (h : Good B) (i j : Fin 4) :
    form (B i) (dual B j) = if i = j then 1 else 0 := by
  simpa [form, matrix, inverse, Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun A : Mat => A i j) (mul_inverse h)

private theorem row_combo {B : Rows} (h : Good B) (a : Idx) :
    row a = ∑ i, coordinate B a i • matrix B i := by
  change row a = ∑ i, ((row a) ᵥ* inverse B) i • matrix B i
  rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul, inverse_mul h, Matrix.vecMul_one]

theorem form_combo {B : Rows} (h : Good B) (a : Idx) (v : Vec) :
    form a v = ∑ i, coordinate B a i * form (B i) v := by
  change row a ⬝ᵥ v = (row a ᵥ* inverse B) ⬝ᵥ (matrix B *ᵥ v)
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, inverse_mul h, Matrix.one_mulVec]

private theorem good_of_ne_zero (batch : Batches) {B : Rows} (h : determinant B ≠ 0) : Good B :=
  ((checked batch B).resolve_left h).1

theorem good_charges (batch : Batches) {B : Rows} (h : Good B) :
    (∀ i j : Fin 4, i ≤ j → charge B i j = 0 ∨ charge B i j = 1 ∨ charge B i j = -1) ∧
      HasMinor B := by
  have nz : determinant B ≠ 0 := by rcases h with d | d <;> simp [d]
  exact ((checked batch B).resolve_left nz).2

private theorem good_update (batch : Batches) {B : Rows} (h : Good B) (a : Idx) (i : Fin 4)
    (hi : coordinate B a i ≠ 0) : Good (Function.update B i a) := by
  apply good_of_ne_zero batch
  have heq : matrix (Function.update B i a) = (matrix B).updateRow i (row a) := by
    ext j k
    by_cases hj : j = i <;> simp [matrix, Matrix.updateRow, Function.update, hj]
  rw [determinant_eq, heq, row_combo h a, Matrix.det_updateRow_sum, ← determinant_eq, smul_eq_mul]
  exact mul_ne_zero hi (by rcases h with d | d <;> simp [d])

private theorem good_swap (batch : Batches) {B : Rows} (h : Good B) (i j : Fin 4) :
    Good (B ∘ Equiv.swap i j) := by
  apply good_of_ne_zero batch
  rw [determinant_eq]
  change ((matrix B).submatrix (Equiv.swap i j) id).det ≠ 0
  rw [Matrix.det_permute, ← determinant_eq]
  rcases h with d | d <;> simp [d]

private def score (e : Idx → ℕ) (B : Rows) : ℕ :=
  4 * e (B 0) + 3 * e (B 1) + 2 * e (B 2) + e (B 3)

/-- An ordered maximum-weight basis obeys the required greedy exchange condition. -/
theorem weighted_basis (batch : Batches) (e : Idx → ℕ) :
    ∃ B : Rows, Good B ∧ (∀ i j : Fin 4, i ≤ j → e (B j) ≤ e (B i)) ∧
      ∀ a i, coordinate B a i ≠ 0 → e a ≤ e (B i) := by
  classical
  let choices : Finset Rows := Finset.univ.filter Good
  have mem (B : Rows) : B ∈ choices ↔ Good B := by simp [choices]
  have start : Good (![(0,0), (0,1), (1,0), (1,1)] : Rows) := by decide +kernel
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image choices (score e) ⟨_, (mem _).mpr start⟩
  have good := (mem B).mp hB
  refine ⟨B, good, fun i j hij => ?_, fun a i hi => ?_⟩
  · have hs := hmax (B ∘ Equiv.swap i j) ((mem _).mpr (good_swap batch good i j))
    fin_cases i <;> fin_cases j <;>
      simp [score, Equiv.swap_apply_def] at hs hij ⊢ <;> omega
  · have hs := hmax (Function.update B i a) ((mem _).mpr (good_update batch good a i hi))
    fin_cases i <;> simp [score, Function.update] at hs ⊢ <;> omega

#print axioms weighted_basis

end OMA.SemiMagicCubes.WholeSquareSaturatedLattice
