import WholeSquareRectangleContent

/-! A residue control attaining both primewise budget ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleContent

open ResearchClaims WholeSquarePairContentHeight

private def unitRoot (a : ℕ) : ℤ := (a^167 % 625 : ℕ)

def control : Grid ℤ :=
  ![![5, 10, unitRoot 126], ![15, 20, unitRoot 251],
    ![unitRoot 126, unitRoot 376, unitRoot 127]]

theorem control_additive :
    ∀ i j : Fin 3,
      (control i j : ZMod 625)^3 + (control 0 0 : ZMod 625)^3 =
        (control i 0 : ZMod 625)^3 + (control 0 j : ZMod 625)^3 := by decide +kernel

theorem control_block : Block 5 control (2,2) := by
  have inside : ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 → (5 : ℤ) ∣ control i j := by decide +kernel
  have outsideRow : ∀ j : Fin 3, j ≠ 2 → ¬ (5 : ℤ) ∣ control 2 j := by decide +kernel
  have outsideCol : ∀ i : Fin 3, i ≠ 2 → ¬ (5 : ℤ) ∣ control i 2 := by decide +kernel
  exact ⟨inside, outsideRow, outsideCol⟩

/-- At this residue configuration the block exponent is 5, while the
root-step and cube-gap products have orders 10 and 6 respectively. -/
theorem control_orders :
    diagonalDepth control (2,2) 5 = 2 ∧ blockDepth control (2,2) 5 = 1 ∧
      exponent control (2,2) 5 = 5 ∧ padicValInt 5 (rootSteps control) = 10 ∧
      padicValInt 5 (SixGaps.gapProduct control) = 6 := by decide +kernel

#print axioms control_additive
#print axioms control_block
#print axioms control_orders

end OMA.SemiMagicCubes.WholeSquareRectangleContent
