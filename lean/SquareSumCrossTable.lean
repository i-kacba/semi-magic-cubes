import Mathlib.Tactic

/-! Row and column sums of squares of a 3×3 semi-magic square.

In additive coordinates the semi-magic square is

    P1 - Q0   P0 - Q1   P2 - Q2
    P2 - Q1   P1 - Q2   P0 - Q0
    P0 - Q2   P2 - Q0   P1 - Q1

with every line sum `P0 + P1 + P2 - (Q0 + Q1 + Q2)`. Let `rowSq r` and `colSq m` be the
sums of squares of its rows and columns. The two triples have equal sums and equal
second symmetric functions, and their cubics differ by the constant `-8 Δ`, where `Δ` is
the product of the six gaps. Hence the cross table `colSq m - rowSq r` has all six line
products equal to `-8 Δ`. For a square of cubes the entries of the cross table are
differences of two sums of two sixth powers.

This is the rectangle identity in second-moment form: each cross entry is twice the
product of one `P` gap and one `Q` gap (`cross_entry_gaps`), so the cross table is twice
the rank-one cofactor matrix of the additive table. -/
namespace OMA.SemiMagicCubes.SquareSumCrossTable

variable {R : Type*} [CommRing R]

/-- Sum of squares of row `0`, `1`, `2`. -/
def rowSq0 (P0 P1 P2 Q0 Q1 Q2 : R) : R := (P1 - Q0) ^ 2 + (P0 - Q1) ^ 2 + (P2 - Q2) ^ 2
def rowSq1 (P0 P1 P2 Q0 Q1 Q2 : R) : R := (P2 - Q1) ^ 2 + (P1 - Q2) ^ 2 + (P0 - Q0) ^ 2
def rowSq2 (P0 P1 P2 Q0 Q1 Q2 : R) : R := (P0 - Q2) ^ 2 + (P2 - Q0) ^ 2 + (P1 - Q1) ^ 2

/-- Sum of squares of column `0`, `1`, `2`. -/
def colSq0 (P0 P1 P2 Q0 Q1 Q2 : R) : R := (P1 - Q0) ^ 2 + (P2 - Q1) ^ 2 + (P0 - Q2) ^ 2
def colSq1 (P0 P1 P2 Q0 Q1 Q2 : R) : R := (P0 - Q1) ^ 2 + (P1 - Q2) ^ 2 + (P2 - Q0) ^ 2
def colSq2 (P0 P1 P2 Q0 Q1 Q2 : R) : R := (P2 - Q2) ^ 2 + (P0 - Q0) ^ 2 + (P1 - Q1) ^ 2

/-- The product of the six gaps. -/
def gapProduct (P0 P1 P2 Q0 Q1 Q2 : R) : R :=
  (P0 - P1) * (P0 - P2) * (P1 - P2) * ((Q0 - Q1) * (Q0 - Q2) * (Q1 - Q2))

/-- The displayed array is semi-magic: all six line sums agree. -/
theorem line_sums (P0 P1 P2 Q0 Q1 Q2 : R) :
    (P1 - Q0) + (P0 - Q1) + (P2 - Q2) = P0 + P1 + P2 - (Q0 + Q1 + Q2)
      ∧ (P2 - Q1) + (P1 - Q2) + (P0 - Q0) = P0 + P1 + P2 - (Q0 + Q1 + Q2)
      ∧ (P0 - Q2) + (P2 - Q0) + (P1 - Q1) = P0 + P1 + P2 - (Q0 + Q1 + Q2)
      ∧ (P1 - Q0) + (P2 - Q1) + (P0 - Q2) = P0 + P1 + P2 - (Q0 + Q1 + Q2)
      ∧ (P0 - Q1) + (P1 - Q2) + (P2 - Q0) = P0 + P1 + P2 - (Q0 + Q1 + Q2)
      ∧ (P2 - Q2) + (P0 - Q0) + (P1 - Q1) = P0 + P1 + P2 - (Q0 + Q1 + Q2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Equal first symmetric functions. -/
theorem sum_eq (P0 P1 P2 Q0 Q1 Q2 : R) :
    rowSq0 P0 P1 P2 Q0 Q1 Q2 + rowSq1 P0 P1 P2 Q0 Q1 Q2 + rowSq2 P0 P1 P2 Q0 Q1 Q2
      = colSq0 P0 P1 P2 Q0 Q1 Q2 + colSq1 P0 P1 P2 Q0 Q1 Q2 + colSq2 P0 P1 P2 Q0 Q1 Q2 := by
  unfold rowSq0 rowSq1 rowSq2 colSq0 colSq1 colSq2
  ring

/-- Equal second symmetric functions. -/
theorem second_eq (P0 P1 P2 Q0 Q1 Q2 : R) :
    rowSq0 P0 P1 P2 Q0 Q1 Q2 * rowSq1 P0 P1 P2 Q0 Q1 Q2
        + rowSq0 P0 P1 P2 Q0 Q1 Q2 * rowSq2 P0 P1 P2 Q0 Q1 Q2
        + rowSq1 P0 P1 P2 Q0 Q1 Q2 * rowSq2 P0 P1 P2 Q0 Q1 Q2
      = colSq0 P0 P1 P2 Q0 Q1 Q2 * colSq1 P0 P1 P2 Q0 Q1 Q2
        + colSq0 P0 P1 P2 Q0 Q1 Q2 * colSq2 P0 P1 P2 Q0 Q1 Q2
        + colSq1 P0 P1 P2 Q0 Q1 Q2 * colSq2 P0 P1 P2 Q0 Q1 Q2 := by
  unfold rowSq0 rowSq1 rowSq2 colSq0 colSq1 colSq2
  ring

/-- The two cubics differ by the constant `-8 Δ`. -/
theorem cubic_shift (P0 P1 P2 Q0 Q1 Q2 T : R) :
    (T - rowSq0 P0 P1 P2 Q0 Q1 Q2) * (T - rowSq1 P0 P1 P2 Q0 Q1 Q2)
        * (T - rowSq2 P0 P1 P2 Q0 Q1 Q2)
      - (T - colSq0 P0 P1 P2 Q0 Q1 Q2) * (T - colSq1 P0 P1 P2 Q0 Q1 Q2)
        * (T - colSq2 P0 P1 P2 Q0 Q1 Q2)
      = -8 * gapProduct P0 P1 P2 Q0 Q1 Q2 := by
  unfold rowSq0 rowSq1 rowSq2 colSq0 colSq1 colSq2 gapProduct
  ring

/-- Column line products of the cross table `colSq m - rowSq r`. -/
theorem column_products (P0 P1 P2 Q0 Q1 Q2 : R) :
    (colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)
        * (colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2)
        * (colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2)
        = -8 * gapProduct P0 P1 P2 Q0 Q1 Q2
      ∧ (colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)
        * (colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2)
        * (colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2)
        = -8 * gapProduct P0 P1 P2 Q0 Q1 Q2
      ∧ (colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)
        * (colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2)
        * (colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2)
        = -8 * gapProduct P0 P1 P2 Q0 Q1 Q2 := by
  unfold rowSq0 rowSq1 rowSq2 colSq0 colSq1 colSq2 gapProduct
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Row line products of the cross table `colSq m - rowSq r`. -/
theorem row_products (P0 P1 P2 Q0 Q1 Q2 : R) :
    (colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)
        * (colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)
        * (colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)
        = -8 * gapProduct P0 P1 P2 Q0 Q1 Q2
      ∧ (colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2)
        * (colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2)
        * (colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2)
        = -8 * gapProduct P0 P1 P2 Q0 Q1 Q2
      ∧ (colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2)
        * (colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2)
        * (colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2)
        = -8 * gapProduct P0 P1 P2 Q0 Q1 Q2 := by
  unfold rowSq0 rowSq1 rowSq2 colSq0 colSq1 colSq2 gapProduct
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- A cross entry is a difference of two sums of two squares: the shared cell cancels. -/
theorem cross_entry (P0 P1 P2 Q0 Q1 Q2 : R) :
    colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2
      = ((P2 - Q1) ^ 2 + (P0 - Q2) ^ 2) - ((P0 - Q1) ^ 2 + (P2 - Q2) ^ 2) := by
  unfold rowSq0 colSq0
  ring

/-- Each cross entry is twice the product of the two opposite gaps. The nine entries
    are `2 (Pa - Pb) (Qc - Qd)` over the three `P` gaps and the three `Q` gaps. -/
theorem cross_entry_gaps (P0 P1 P2 Q0 Q1 Q2 : R) :
    colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P0 - P2) * (Q1 - Q2))
      ∧ colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P1 - P2) * (Q0 - Q2))
      ∧ colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P0 - P1) * (Q1 - Q0))
      ∧ colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P0 - P1) * (Q0 - Q2))
      ∧ colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P0 - P2) * (Q0 - Q1))
      ∧ colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq1 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P1 - P2) * (Q2 - Q1))
      ∧ colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P1 - P2) * (Q1 - Q0))
      ∧ colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P0 - P1) * (Q2 - Q1))
      ∧ colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq2 P0 P1 P2 Q0 Q1 Q2 = 2 * ((P0 - P2) * (Q2 - Q0)) := by
  unfold rowSq0 rowSq1 rowSq2 colSq0 colSq1 colSq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The four entries of a 2×2 block sum to the line sum plus the complementary cell. -/
theorem block_sum (P0 P1 P2 Q0 Q1 Q2 : R) :
    (P1 - Q0) + (P0 - Q1) + (P2 - Q1) + (P1 - Q2)
      = (P0 + P1 + P2 - (Q0 + Q1 + Q2)) + (P1 - Q1) := by
  ring

/-- A nonzero difference of two cubes is at least quadratic in the larger root. -/
theorem cube_gap_lower (U V : ℕ) (h : V < U) : 3 * U ^ 2 + 1 ≤ (U ^ 3 - V ^ 3) + 3 * U := by
  have hV : V ≤ U - 1 := by omega
  have hc : V ^ 3 ≤ (U - 1) ^ 3 := Nat.pow_le_pow_left hV 3
  obtain ⟨k, rfl⟩ : ∃ k, U = k + 1 := ⟨U - 1, by omega⟩
  have e : (k + 1 - 1) ^ 3 = k ^ 3 := by simp
  rw [e] at hc
  have e2 : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
  have e3 : 3 * (k + 1) ^ 2 + 1 = 3 * k ^ 2 + 6 * k + 4 := by ring
  rw [e3]
  have hle : V ^ 3 ≤ (k + 1) ^ 3 := by rw [e2]; omega
  have hsub : (k + 1) ^ 3 - V ^ 3 + V ^ 3 = (k + 1) ^ 3 := Nat.sub_add_cancel hle
  omega

/-- Over the integers every cross entry divides `8 Δ`. -/
theorem cross_entry_dvd (P0 P1 P2 Q0 Q1 Q2 : ℤ) :
    (colSq0 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2) ∣ 8 * gapProduct P0 P1 P2 Q0 Q1 Q2 := by
  have h := (row_products P0 P1 P2 Q0 Q1 Q2).1
  refine ⟨-((colSq1 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)
    * (colSq2 P0 P1 P2 Q0 Q1 Q2 - rowSq0 P0 P1 P2 Q0 Q1 Q2)), ?_⟩
  linear_combination h

/-- The off-diagonal Gram entry of rows `0` and `1` is determined by the sum of squares
    of row `2`: twice the Gram entry is `S² - σ + 2 rowSq2`. -/
theorem gram_entry (P0 P1 P2 Q0 Q1 Q2 : R) :
    2 * ((P1 - Q0) * (P2 - Q1) + (P0 - Q1) * (P1 - Q2) + (P2 - Q2) * (P0 - Q0))
      = (P0 + P1 + P2 - (Q0 + Q1 + Q2)) ^ 2
        - (rowSq0 P0 P1 P2 Q0 Q1 Q2 + rowSq1 P0 P1 P2 Q0 Q1 Q2 + rowSq2 P0 P1 P2 Q0 Q1 Q2)
        + 2 * rowSq2 P0 P1 P2 Q0 Q1 Q2 := by
  unfold rowSq0 rowSq1 rowSq2
  ring

/-- The three pairings of a 2×2 block: vertical and diagonal differences. -/
theorem pairing_squares (w x y z : R) :
    (w * y - x * z) ^ 2 - (w * z - x * y) ^ 2 = (w ^ 2 - x ^ 2) * (y ^ 2 - z ^ 2) := by
  ring

/-- Two vertical pairing gaps sharing a row add up to a product in that row. Here the
    three rows are `(w, x, ·)`, `(y, z, ·)`, `(S - w - y, S - x - z, ·)` and the first row
    has third entry `S - w - x`. -/
theorem linked_vertical_gaps (S w x y z : R) :
    (w * y - x * z) + (w * (S - w - y) - x * (S - x - z)) = (S - w - x) * (w - x) := by
  ring

/-- The numerical example `P = (5, 7, 12)`, `Q = (0, 1, 3)`. -/
theorem example_values :
    rowSq0 (5 : ℤ) 7 12 0 1 3 = 146 ∧ rowSq1 (5 : ℤ) 7 12 0 1 3 = 162
      ∧ rowSq2 (5 : ℤ) 7 12 0 1 3 = 184 ∧ colSq0 (5 : ℤ) 7 12 0 1 3 = 174
      ∧ colSq1 (5 : ℤ) 7 12 0 1 3 = 176 ∧ colSq2 (5 : ℤ) 7 12 0 1 3 = 142
      ∧ -8 * gapProduct (5 : ℤ) 7 12 0 1 3 = -3360 := by
  unfold rowSq0 rowSq1 rowSq2 colSq0 colSq1 colSq2 gapProduct
  norm_num

end OMA.SemiMagicCubes.SquareSumCrossTable

#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.line_sums
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.sum_eq
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.second_eq
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.cubic_shift
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.column_products
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.row_products
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.cross_entry
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.cross_entry_gaps
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.block_sum
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.cube_gap_lower
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.cross_entry_dvd
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.gram_entry
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.pairing_squares
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.linked_vertical_gaps
#print axioms OMA.SemiMagicCubes.SquareSumCrossTable.example_values
