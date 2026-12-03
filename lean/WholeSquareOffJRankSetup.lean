import WholeSquareOffJRankData

/-!
# Degree-four Macaulay rank at the reviewed off-J certificate point

Only for `MagicSquares.exists_semi_magic_square_cubes`. The finite statement uses the
eight quadratic and eight cubic residuals at the specified ordering and tangent pivots.
-/

namespace OMA.SemiMagicCubes.OffJ

open scoped BigOperators

def degree (e : Exponent) : ℕ := e.1.val + e.2.1.val + e.2.2.1.val + e.2.2.2.val

theorem mons1_complete : ∀ e : Exponent, e ∈ mons1.toList ↔ degree e = 1 := by
  intro ⟨i, j, k, l⟩
  revert j k l
  fin_cases i <;> decide

theorem mons2_complete : ∀ e : Exponent, e ∈ mons2.toList ↔ degree e = 2 := by
  intro ⟨i, j, k, l⟩
  revert j k l
  fin_cases i <;> decide

theorem mons3_complete : ∀ e : Exponent, e ∈ mons3.toList ↔ degree e = 3 := by
  intro ⟨i, j, k, l⟩
  revert j k l
  fin_cases i <;> decide

theorem mons4_complete : ∀ e : Exponent, e ∈ mons4.toList ↔ degree e = 4 := by
  intro ⟨i, j, k, l⟩
  revert j k l
  fin_cases i <;> decide

/-- Every ordinary monomial of degree at most four fits the bounded exponent type. -/
theorem exponent_covers (a b c d : ℕ) (h : a + b + c + d ≤ 4) :
    ∃ e : Exponent, (e.1.val, e.2.1.val, e.2.2.1.val, e.2.2.2.val) = (a, b, c, d) :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, by omega⟩), rfl⟩

theorem monomials_nodup :
    mons1.toList.Nodup ∧ mons2.toList.Nodup ∧
    mons3.toList.Nodup ∧ mons4.toList.Nodup := by decide

theorem pivot_rows_nodup : pivotRows.toList.Nodup := by decide

/-- Naturals, so the comparison of exponents uses no modular wraparound. -/
def addExponent (a b : Exponent) : ℕ × ℕ × ℕ × ℕ :=
  (a.1.val + b.1.val, a.2.1.val + b.2.1.val,
    a.2.2.1.val + b.2.2.1.val, a.2.2.2.val + b.2.2.2.val)

def macaulay : Matrix MacaulayRow (Fin 35) F
  | .inl (i, k), c =>
    ∑ j : Fin 10, if addExponent mons2[j] mons2[k] = addExponent mons4[c] (0, 0, 0, 0)
      then quadrics[i][j] else 0
  | .inr (i, k), c =>
    ∑ j : Fin 20, if addExponent mons3[j] mons1[k] = addExponent mons4[c] (0, 0, 0, 0)
      then cubics[i][j] else 0

def selected : Matrix (Fin 35) (Fin 35) F :=
  fun i j => macaulay pivotRows[i] j

def minor : Matrix (Fin 35) (Fin 35) F := fun i j => minorData[i][j]
def leftInverse : Matrix (Fin 35) (Fin 35) F := fun i j => inverseData[i][j]


end OMA.SemiMagicCubes.OffJ
