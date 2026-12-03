import WholeSquareOffJTangentData

/-! The fixed nonzero-cell chart and ordered Fermat intersections of the reviewed witness. -/

namespace OMA.SemiMagicCubes.OffJ

def gridValues {R : Type*} [Add R] [Sub R] (s a b c d : R) : Vector R 9 :=
  #v[a, b, s - a - b, c, d, s - c - d, s - a - c, s - b - d, a + b + c + d - s]

def point : Vector F 4 := #v[72, 73, 82, 30]
def roots : Vector F 9 := #v[63, 46, 79, 33, 76, 10, 64, 100, 78]

private def pairs : Vector (Fin 3 × Fin 3) 3 := #v[(0, 1), (0, 2), (1, 2)]

def cellsOfLine (line : Fin 6) (j : Fin 3) : Fin 9 × Fin 9 :=
  let k : Fin 3 := ⟨line.val % 3, Nat.mod_lt _ (by decide)⟩
  let pair := pairs[k]
  let index (i : Fin 3) : Fin 9 :=
    if line.val < 3 then ⟨3 * i.val + j.val, by omega⟩
    else ⟨3 * j.val + i.val, by omega⟩
  (index pair.1, index pair.2)

def lineCoeff (line : Fin 6) (j : Fin 3) : F :=
  let (i, k) := cellsOfLine line j
  roots[i] * roots[k]

def orderedPoints : Vector (Vector (F × F) 3) 6 := #v[
  #v[(42, 85), (68, 58), (69, 22)],
  #v[(11, 33), (48, 26), (49, 34)],
  #v[(19, 2), (69, 22), (74, 24)],
  #v[(1, 75), (77, 95), (94, 41)],
  #v[(13, 5), (74, 24), (83, 98)],
  #v[(10, 82), (71, 39), (94, 41)]
]

def logLine (i : Fin 12) : Fin 6 := ⟨i.val / 2, by omega⟩
def logPoint (i : Fin 12) : Fin 3 := ⟨i.val % 2, by omega⟩

theorem root_chart : ∀ i : Fin 9,
    roots[i] ^ 3 = (gridValues (1 : F) point[0] point[1] point[2] point[3])[i] ∧
      3 * roots[i] ^ 2 ≠ 0 := by decide

theorem line_chart : ∀ (i : Fin 6) (j : Fin 3),
    let (t, z) := orderedPoints[i][j]
    t ^ 3 + 1 + z ^ 3 = 0 ∧ lineCoeff i 0 * t + lineCoeff i 1 + lineCoeff i 2 * z = 0 ∧
      t ≠ 0 ∧ z ≠ 0 ∧ lineCoeff i 2 ≠ 0 ∧
      lineCoeff i 0 ^ 3 ≠ lineCoeff i 2 ^ 3 ∧
      lineCoeff i 0 * z ^ 2 - lineCoeff i 2 * t ^ 2 ≠ 0 := by decide

theorem point_order : ∀ i : Fin 6,
    orderedPoints[i][0].1.val < orderedPoints[i][1].1.val ∧
      orderedPoints[i][1].1.val < orderedPoints[i][2].1.val := by decide

/-- Every line contributes its first two ordered points, in consecutive rows. -/
theorem log_indices : ∀ (line : Fin 6) (j : Fin 2), ∃! k : Fin 12,
    logLine k = line ∧ (logPoint k).val = j.val := by
  simp only [ExistsUnique]
  decide

def tangent : Matrix (Fin 12) (Fin 4) F := fun i j => tangentData[i][j]
def tangentPivot : Matrix (Fin 4) (Fin 4) F := fun i j => tangent (Fin.castLE (by decide) i) j
private def tangentInv : Matrix (Fin 4) (Fin 4) F := fun i j => tangentInverseData[i][j]

theorem tangent_pivot_invertible :
    ∃ B : Matrix (Fin 4) (Fin 4) F, B * tangentPivot = 1 ∧ tangentPivot * B = 1 := by
  refine ⟨tangentInv, Matrix.ext ?_, Matrix.ext ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

#print axioms root_chart
#print axioms line_chart
#print axioms point_order
#print axioms log_indices
#print axioms tangent_pivot_invertible

end OMA.SemiMagicCubes.OffJ
