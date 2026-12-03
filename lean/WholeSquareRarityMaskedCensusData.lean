import WholeSquareRarityMaskedCensus

/-! Full-cap arithmetic via pinned compiled Lean. The census transfer and
selection proofs use the ordinary kernel. The independent small-cap module
checks its closed arithmetic by kernel reduction. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

private theorem numeric_row : countList 700 (cores 180) .row = ⟨2057730,803,0⟩ := by
  native_decide

private theorem numeric_column : countList 700 (cores 180) .column = ⟨4036033,2024,0⟩ := by
  native_decide

private theorem numeric_interior : countList 700 (cores 180) .interior = ⟨6712520,2865,1⟩ := by
  native_decide

theorem exact_row : scanList 700 (cores 180) .row = ⟨2057730,803,0⟩ := by
  rw [← count_exact (by decide : 700 ≤ 700), numeric_row]

theorem exact_column : scanList 700 (cores 180) .column = ⟨4036033,2024,0⟩ := by
  rw [← count_exact (by decide : 700 ≤ 700), numeric_column]

theorem exact_interior : scanList 700 (cores 180) .interior = ⟨6712520,2865,1⟩ := by
  rw [← count_exact (by decide : 700 ≤ 700), numeric_interior]

#print axioms exact_row
#print axioms exact_column
#print axioms exact_interior

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus
