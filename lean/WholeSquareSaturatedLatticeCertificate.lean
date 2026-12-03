import WholeSquareMixedLattice
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Finite arithmetic certificate for the nine-form basis configurations. -/

namespace OMA.SemiMagicCubes.WholeSquareSaturatedLattice

open WholeSquareMixedLattice
open scoped BigOperators

abbrev Idx := Fin 3 × Fin 3
abbrev Rows := Fin 4 → Idx
abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

def row (a : Idx) : Vec :=
  ![![![1,0,0,0], ![0,1,0,0], ![1,1,0,0]],
    ![![0,0,1,0], ![0,0,0,1], ![0,0,1,1]],
    ![![1,0,1,0], ![0,1,0,1], ![1,1,1,1]]] a.1 a.2

def form (a : Idx) (v : Vec) : ℤ := ∑ i, row a i * v i

theorem form_eq (a : Idx) (v : Vec) : form a v = rectangles v a.1 a.2 := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j <;> simp [form, row, rectangles, Fin.sum_univ_succ, add_assoc]

def matrix (B : Rows) : Mat := fun i => row (B i)

def det3 (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
  - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
  + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

def cof (A : Mat) (i j : Fin 4) : ℤ :=
  (-1)^((i : ℕ) + (j : ℕ)) * det3 (A.submatrix i.succAbove j.succAbove)

def determinant (B : Rows) : ℤ := ∑ j, matrix B 0 j * cof (matrix B) 0 j

theorem determinant_eq (B : Rows) : determinant B = (matrix B).det := by
  rw [Matrix.det_succ_row (matrix B) 0]
  apply Finset.sum_congr rfl
  intro j _
  rw [cof, det3, Matrix.det_fin_three]
  ring

theorem cof_eq (A : Mat) (i j : Fin 4) : cof A i j = A.adjugate j i := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i, Finset.sum_eq_single j]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one,
      Matrix.submatrix_updateRow_succAbove, Matrix.det_fin_three]
    rfl
  · intro l _ hl
    simp only [Matrix.updateRow_self, Pi.single_eq_of_ne hl, mul_zero, zero_mul]
  · simp

def dual (B : Rows) (i : Fin 4) : Vec := fun j => determinant B * cof (matrix B) i j

def coordinate (B : Rows) (a : Idx) (i : Fin 4) : ℤ := form a (dual B i)

/-- Largest index with a nonzero coefficient, with zero used as the default. -/
def tailIndex (B : Rows) (a : Idx) : Fin 4 :=
  if coordinate B a 3 ≠ 0 then 3 else if coordinate B a 2 ≠ 0 then 2
  else if coordinate B a 1 ≠ 0 then 1 else 0

theorem le_tailIndex {B : Rows} {a : Idx} {i : Fin 4} (hi : coordinate B a i ≠ 0) :
    i ≤ tailIndex B a := by
  fin_cases i <;> unfold tailIndex <;> split_ifs <;> first | contradiction | decide

def charge (B : Rows) (i j : Fin 4) : ℤ :=
  if i = j then Q (dual B i) else polar (dual B i) (dual B j)

/-- Each ordered opposite product is dominated by a present determinant monomial. -/
def Dominated (B : Rows) (a b : Idx) : Prop :=
  ∃ i j : Fin 4, i ≤ j ∧ charge B i j ≠ 0 ∧
    min (tailIndex B a) (tailIndex B b) ≤ i ∧ max (tailIndex B a) (tailIndex B b) ≤ j

/-- The selected minor has both of its opposite products dominated. -/
def HasMinor (B : Rows) : Prop :=
  ∃ i k j l : Fin 3, i < k ∧ j < l ∧
    Dominated B (i,j) (k,l) ∧ Dominated B (i,l) (k,j)

def Good (B : Rows) : Prop := determinant B = 1 ∨ determinant B = -1

def Checked (B : Rows) : Prop := determinant B = 0 ∨
  (Good B ∧ (∀ i j : Fin 4, i ≤ j → charge B i j = 0 ∨ charge B i j = 1 ∨
    charge B i j = -1) ∧ HasMinor B)

instance (B : Rows) (a b : Idx) : Decidable (Dominated B a b) := by unfold Dominated; infer_instance
instance (B : Rows) : Decidable (HasMinor B) := by unfold HasMinor; infer_instance
instance (B : Rows) : Decidable (Good B) := by unfold Good; infer_instance
instance (B : Rows) : Decidable (Checked B) := by unfold Checked; infer_instance

private def pairs4 : List (Fin 4 × Fin 4) :=
  [(0,0),(0,1),(0,2),(0,3),(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)]

private theorem mem_pairs4 (i j : Fin 4) : (i,j) ∈ pairs4 ↔ i ≤ j := by
  fin_cases i <;> fin_cases j <;> decide

private def pairs3 : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]

private theorem mem_pairs3 (i j : Fin 3) : (i,j) ∈ pairs3 ↔ i < j := by
  fin_cases i <;> fin_cases j <;> decide

private def dominates (B : Rows) (a b : Idx) : Bool :=
  let x := tailIndex B a
  let y := tailIndex B b
  pairs4.any fun (i,j) => charge B i j != 0 && decide (min x y ≤ i ∧ max x y ≤ j)

private theorem dominates_spec (B : Rows) (a b : Idx) : dominates B a b = true ↔ Dominated B a b := by
  simp only [dominates, List.any_eq_true, Prod.exists, mem_pairs4, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq, Dominated]

private def checkMinor (B : Rows) : Bool :=
  pairs3.any fun (i,k) => pairs3.any fun (j,l) => dominates B (i,j) (k,l) && dominates B (i,l) (k,j)

private theorem checkMinor_spec (B : Rows) : checkMinor B = true ↔ HasMinor B := by
  simp only [checkMinor, List.any_eq_true, Prod.exists, mem_pairs3, Bool.and_eq_true, dominates_spec, HasMinor]
  constructor
  · rintro ⟨i,k,hik,j,l,hjl,hpos,hneg⟩
    exact ⟨i,k,j,l,hik,hjl,hpos,hneg⟩
  · rintro ⟨i,k,j,l,hik,hjl,hpos,hneg⟩
    exact ⟨i,k,hik,j,l,hjl,hpos,hneg⟩

private def checkRows (B : Rows) : Bool :=
  let d := determinant B
  d == 0 || ((d == 1 || d == -1) &&
    (pairs4.all fun (i,j) => let c := charge B i j; c == 0 || c == 1 || c == -1) && checkMinor B)

private theorem checkRows_spec (B : Rows) (h : checkRows B = true) : Checked B := by
  simpa only [checkRows, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Prod.forall, mem_pairs4, checkMinor_spec, Checked, Good, or_assoc, and_assoc] using h

private def indices : List Idx :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

private theorem mem_indices (a : Idx) : a ∈ indices := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> fin_cases j <;> decide

private def checkFrom (a b : Idx) : Bool :=
  indices.all fun c => indices.all fun d => checkRows ![a,b,c,d]

/-- The finite check has one batch for each choice of the first two rows. -/
def Batches : Prop := ∀ a b : Idx, checkFrom a b = true

theorem checked (batch : Batches) (B : Rows) : Checked B := by
  have h := batch (B 0) (B 1)
  simp only [checkFrom, List.all_eq_true] at h
  have eq : B = ![B 0, B 1, B 2, B 3] := by
    funext i
    fin_cases i <;> rfl
  exact eq ▸ checkRows_spec _ (h _ (mem_indices _) _ (mem_indices _))

#print axioms cof_eq
#print axioms checked

end OMA.SemiMagicCubes.WholeSquareSaturatedLattice
