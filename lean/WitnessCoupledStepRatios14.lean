import WitnessCoupledStepRatios

/-! The two coupled axes determined by the saved seed 14 and its right-gap control. -/

namespace OMA.WitnessCoupledStepRatios.Seed14

open OMA.WitnessCoupledStepRatios
open OMA.WitnessRankTwoGap (cubeRat)

def H : ℕ := 961332631484589
def K : ℕ := 7304232999693357
def V : ℕ := 3986233979737464
def W : ℕ := 222448599506877056
def baseline : ℚ := 57382926843411

def R : List Key := keys [(32,7),(56,37)]
def S : List Key := keys [(193903,15093),(217891,35217)]

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
theorem row_scan :
    R.length = 648 ∧ (R.filter (window H K)).length = 281 ∧
    squareScales H K R = [((32,7),4716275733),((56,37),4716275733)] := by
  decide +kernel

#print axioms OMA.WitnessCoupledStepRatios.Seed14.row_scan

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
theorem col_scan :
    S.length = 649 ∧ (S.filter (window V W)).length = 115 ∧
    squareScales V W S = [((193903,15093),8),((217891,35217),8)] := by
  decide +kernel

#print axioms OMA.WitnessCoupledStepRatios.Seed14.col_scan

theorem row_roster : roster H K R = [159315^3,38571^3] := by
  rw [roster_from_scales,row_scan.2.2]
  decide +kernel

theorem col_roster : roster V W S = [194532^3,100620^3] := by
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

end OMA.WitnessCoupledStepRatios.Seed14

#print axioms OMA.WitnessCoupledStepRatios.Seed14.row_roster
#print axioms OMA.WitnessCoupledStepRatios.Seed14.col_roster
#print axioms OMA.WitnessCoupledStepRatios.Seed14.joined
#print axioms OMA.WitnessCoupledStepRatios.Seed14.control_cells
#print axioms OMA.WitnessCoupledStepRatios.Seed14.no_grid
