import WholeSquareDistinctPhaseControl
import WholeSquareRepeatedPhaseLocal

/-! A surviving split pattern with unit Vandermondes of both correction triples. -/
namespace OMA.SemiMagicCubes.WholeSquareRowProductErrorControl

open ResearchClaims WholeSquareMixedMinor WholeSquareDistinctPhase

private def control : Grid (ZMod 31) := ![![1,17,11],![1,23,24],![4,8,6]]

private def correction (g : Grid (ZMod 31)) (i : Fin 3) : ZMod 31 :=
  rowProduct g i - g i 0^3

private def vdm (b : Fin 3 → ZMod 31) : ZMod 31 :=
  (b 1-b 0)*(b 2-b 0)*(b 2-b 1)

/-- The repeated-phase control leaves both correction Vandermondes prime to 31. -/
theorem both_unit31 :
    (∀ i j, control i j^3+control 0 0^3=control i 0^3+control 0 j^3) ∧
    (∀ i j, control i j ≠ 0) ∧
    (fun j => control 1 j / control 0 j) = (![1,5,5] : Fin 3 → ZMod 31) ∧
    (Matrix.of control).det = 25 ∧ minor control = 15 ∧
    correction control = (![0,24,4] : Fin 3 → ZMod 31) ∧
    correction (SixGaps.transpose control) = (![3,13,5] : Fin 3 → ZMod 31) ∧
    vdm (correction control) ≠ 0 ∧
    vdm (correction (SixGaps.transpose control)) ≠ 0 := by
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  decide +kernel

#print axioms both_unit31

end OMA.SemiMagicCubes.WholeSquareRowProductErrorControl
