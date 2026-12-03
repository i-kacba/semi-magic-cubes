import WitnessDriftMordellSearch

/-! A positive trial outside all three R79 lattices, failing at the midpoint. -/

namespace OMA.WitnessDriftMordellSearch

open OMA.SemiMagicCubes (cell)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessMovingWeight (cubeResidue)

def control : Pt := (candidate 0 (1,-1)).getD (0,0)
def middleValue : ℚ := control.1^3+(M 0:ℚ)

def trial : Fin 3 → Fin 3 → ℚ :=
  ![![((base 0 0).1:ℚ)^3,((base 0 1).1:ℚ)^3,((base 0 2).1:ℚ)^3],
    ![((base 0 0).2:ℚ)^3,((base 0 1).2:ℚ)^3,((base 0 2).2:ℚ)^3],
    ![control.1^3,middleValue,control.2^3]]

def arranged (i j : Fin 3) : ℚ := trial (cell (i,j)).1 (cell (i,j)).2
def rowSum (i : Fin 3) : ℚ := arranged i 0+arranged i 1+arranged i 2
def colSum (i : Fin 3) : ℚ := arranged 0 i+arranged 1 i+arranged 2 i

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem control_verified :
    candidate 0 (1,-1)=some control ∧ 0 < control.1 ∧ 0 < control.2 ∧ 3 < control.1.den ∧
    ((List.finRange 3).all fun i => (List.finRange 3).all fun j => decide (0 < trial i j))=true ∧
    (((List.finRange 3).flatMap fun i => (List.finRange 3).map (trial i)).eraseDups).length=9 ∧
    ((List.finRange 3).all fun i => decide (rowSum i=rowSum 0 ∧ colSum i=rowSum 0))=true ∧
    cubeRat middleValue=false ∧ middleValue.num%61=43 ∧ middleValue.den%61=37 ∧
    (37*16 : ℕ)%61=43 ∧ cubeResidue 61 16=false := by
  decide +kernel

theorem control_noncube (z : ℚ) : z^3 ≠ middleValue := by
  intro h
  have hc : cubeRat (z^3)=true := cubeRat_of_cube z
  rw [h,control_verified.2.2.2.2.2.2.2.1] at hc
  contradiction

end OMA.WitnessDriftMordellSearch

#print axioms OMA.WitnessDriftMordellSearch.control_verified
#print axioms OMA.WitnessDriftMordellSearch.control_noncube
