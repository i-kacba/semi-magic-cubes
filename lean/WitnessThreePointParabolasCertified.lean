import WitnessThreePointParabolasH13
import WitnessThreePointParabolasV13
import WitnessThreePointParabolasH14
import WitnessThreePointParabolasV14

/-! Coupling the exact R42 axis rosters and testing the forced cells. -/

namespace OMA.WitnessThreePointParabolas.Seed13

open OMA.WitnessThreePointParabolas (newKeys)
open OMA.WitnessCoupledStepRatios (Key allowed common baseKeys grid values no_completion)
open OMA.WitnessCoupledStepRatios.Seed13 (H K V W baseline)
open OMA.WitnessRankTwoGap (cubeRat)

def R : List Key := H13.marks ++ newKeys H K H13.points
def S : List Key := V13.marks ++ newKeys V W V13.points

theorem joined : common H K V W R S = [baseline] := by
  unfold common baseKeys R S
  rw [H13.roster_exact,V13.roster_exact]
  decide +kernel

theorem forced_missing :
    grid H K V W baseline 2 0 = 3383040759155 ∧ cubeRat (grid H K V W baseline 2 0) = false := by
  decide +kernel

theorem no_grid {T : ℚ} (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=grid H K V W T i j)
    (row : ∃ i, allowed R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, allowed S (g 0 j) (g 1 j) (g 2 j)) : False := by
  apply no_completion (by decide : 0 < H) (by decide : 0 < V) ?_ hT pos cells row col
  rw [joined]
  decide +kernel

end OMA.WitnessThreePointParabolas.Seed13

#print axioms OMA.WitnessThreePointParabolas.Seed13.joined
#print axioms OMA.WitnessThreePointParabolas.Seed13.forced_missing
#print axioms OMA.WitnessThreePointParabolas.Seed13.no_grid

namespace OMA.WitnessThreePointParabolas.Seed14

open OMA.WitnessThreePointParabolas (newKeys)
open OMA.WitnessCoupledStepRatios (Key allowed common baseKeys grid values no_completion)
open OMA.WitnessCoupledStepRatios.Seed14 (H K V W baseline)
open OMA.WitnessRankTwoGap (cubeRat)

def R : List Key := H14.marks ++ newKeys H K H14.points
def S : List Key := V14.marks ++ newKeys V W V14.points

theorem joined : common H K V W R S = [baseline] := by
  unfold common baseKeys R S
  rw [H14.roster_exact,V14.roster_exact]
  decide +kernel

theorem forced_missing :
    grid H K V W baseline 2 0 = 222505982433720467 ∧ cubeRat (grid H K V W baseline 2 0) = false := by
  decide +kernel

theorem no_grid {T : ℚ} (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=grid H K V W T i j)
    (row : ∃ i, allowed R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, allowed S (g 0 j) (g 1 j) (g 2 j)) : False := by
  apply no_completion (by decide : 0 < H) (by decide : 0 < V) ?_ hT pos cells row col
  rw [joined]
  decide +kernel

end OMA.WitnessThreePointParabolas.Seed14

#print axioms OMA.WitnessThreePointParabolas.Seed14.joined
#print axioms OMA.WitnessThreePointParabolas.Seed14.forced_missing
#print axioms OMA.WitnessThreePointParabolas.Seed14.no_grid
