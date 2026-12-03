import WitnessCoupledStepRatios

/-! The two coupled axes determined by the saved seed 13 and its right-gap control. -/

namespace OMA.WitnessCoupledStepRatios.Seed13

open OMA.WitnessCoupledStepRatios
open OMA.WitnessRankTwoGap (cubeRat)

def H : ℕ := 65722573
def K : ℕ := 8185174669
def V : ℕ := 258724557
def W : ℕ := 3383032393728
def baseline : ℚ := 8365427

def R : List Key := keys [(192,7),(228,31)]
def S : List Key := keys [(4329,7),(4773,91)]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
theorem row_scan :
    R.length = 649 ∧ (R.filter (window H K)).length = 82 ∧
    squareScales H K R = [((192,7),343),((228,31),343)] := by
  decide +kernel

#print axioms OMA.WitnessCoupledStepRatios.Seed13.row_scan

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
theorem col_scan :
    S.length = 649 ∧ (S.filter (window V W)).length = 12 ∧
    squareScales V W S = [((4329,7),27),((4773,91),27)] := by
  decide +kernel

#print axioms OMA.WitnessCoupledStepRatios.Seed13.col_scan

theorem row_roster : roster H K R = [644^3,203^3] := by
  rw [roster_from_scales,row_scan.2.2]
  decide +kernel

theorem col_roster : roster V W S = [2016^3,420^3] := by
  rw [roster_from_scales,col_scan.2.2]
  decide +kernel

theorem joined : common H K V W R S = [baseline] := by
  simp only [common,baseKeys,row_roster,col_roster]
  decide +kernel

theorem control_cells :
    (values H K V W baseline).all (fun t => decide (0 < t)) = true ∧
    (values H K V W baseline).Nodup ∧
    (values H K V W baseline).map cubeRat = [true,true,true,true,true,true,false,true,true] := by
  decide +kernel

theorem no_grid {T : ℚ} (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=grid H K V W T i j)
    (row : ∃ i, allowed R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, allowed S (g 0 j) (g 1 j) (g 2 j)) : False := by
  apply no_completion (by decide : 0 < H) (by decide : 0 < V) ?_ hT pos cells row col
  rw [joined]
  decide +kernel

end OMA.WitnessCoupledStepRatios.Seed13

#print axioms OMA.WitnessCoupledStepRatios.Seed13.row_roster
#print axioms OMA.WitnessCoupledStepRatios.Seed13.col_roster
#print axioms OMA.WitnessCoupledStepRatios.Seed13.joined
#print axioms OMA.WitnessCoupledStepRatios.Seed13.control_cells
#print axioms OMA.WitnessCoupledStepRatios.Seed13.no_grid
