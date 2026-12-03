import WitnessCommonScaleJoinH13
import WitnessCommonScaleJoinV13
import WitnessCommonScaleJoinH14
import WitnessCommonScaleJoinV14

/-! Labelled agreement, common normalization and the four forced cells. -/

namespace OMA.WitnessCommonScaleJoin.Seed13

open OMA.WitnessCommonScaleJoin
open OMA.WitnessCoupledStepRatios (grid)
open OMA.WitnessCoupledStepRatios.Seed13 (H K V W baseline)
open OMA.WitnessRankTwoGap (cubeRat)

def R : List Line := profiles H K H13.keys
def S : List Line := profiles V W V13.keys

def matched : List (Label × Label) := [
  (⟨baseline,0,H13.firstLine⟩,⟨baseline,1,V13.firstLine⟩),
  (⟨baseline,0,H13.firstLine⟩,⟨baseline,2,V13.secondLine⟩),
  (⟨baseline,1,H13.secondLine⟩,⟨baseline,1,V13.firstLine⟩),
  (⟨baseline,1,H13.secondLine⟩,⟨baseline,2,V13.secondLine⟩)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem join_checked : join (labels V W R) (labels H K S) = matched := by
  unfold R S
  rw [H13.exact_profiles,V13.exact_profiles]
  decide +kernel

#print axioms OMA.WitnessCommonScaleJoin.Seed13.join_checked

theorem normalized_checks : matched.all (fun (a,b) =>
    cubeRat (a.line.scale/b.line.scale) && cubeRat (shared H K V W a b) &&
    (allCells H K V W a b).all (fun v => decide (0 < v)) &&
    decide (allCells H K V W a b).Nodup &&
    decide ((forced H K V W a b).length=4) &&
    decide (((forced H K V W a b).filter cubeRat).length=3) &&
    !cubeRat (normalized H K V W a b 2 0))=true := by
  decide +kernel

theorem no_grid {scale T : ℚ} (hscale : 0 < scale) (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=scale*grid H K V W T i j)
    (row : ∃ i, admitted R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, admitted S (g 0 j) (g 1 j) (g 2 j)) : False := by
  apply no_scaled_grid (H := H) (K := K) (V := V) (W := W) (R := R) (S := S)
    (by decide : 0 < H) (by decide : 0 < V) H13.good V13.good
    ?_ hscale hT pos cells row col
  rw [join_checked]
  decide +kernel

end OMA.WitnessCommonScaleJoin.Seed13

#print axioms OMA.WitnessCommonScaleJoin.Seed13.normalized_checks
#print axioms OMA.WitnessCommonScaleJoin.Seed13.no_grid

namespace OMA.WitnessCommonScaleJoin.Seed14

open OMA.WitnessCommonScaleJoin
open OMA.WitnessCoupledStepRatios (grid)
open OMA.WitnessCoupledStepRatios.Seed14 (H K V W baseline)
open OMA.WitnessRankTwoGap (cubeRat)

def R : List Line := profiles H K H14.keys
def S : List Line := profiles V W V14.keys

def matched : List (Label × Label) := [
  (⟨baseline,0,H14.firstLine⟩,⟨baseline,1,V14.firstLine⟩),
  (⟨baseline,0,H14.firstLine⟩,⟨baseline,2,V14.secondLine⟩),
  (⟨baseline,1,H14.secondLine⟩,⟨baseline,1,V14.firstLine⟩),
  (⟨baseline,1,H14.secondLine⟩,⟨baseline,2,V14.secondLine⟩)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem join_checked : join (labels V W R) (labels H K S) = matched := by
  unfold R S
  rw [H14.exact_profiles,V14.exact_profiles]
  decide +kernel

#print axioms OMA.WitnessCommonScaleJoin.Seed14.join_checked

theorem normalized_checks : matched.all (fun (a,b) =>
    cubeRat (a.line.scale/b.line.scale) && cubeRat (shared H K V W a b) &&
    (allCells H K V W a b).all (fun v => decide (0 < v)) &&
    decide (allCells H K V W a b).Nodup &&
    decide ((forced H K V W a b).length=4) &&
    decide (((forced H K V W a b).filter cubeRat).length=3) &&
    !cubeRat (normalized H K V W a b 2 0))=true := by
  decide +kernel

theorem no_grid {scale T : ℚ} (hscale : 0 < scale) (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=scale*grid H K V W T i j)
    (row : ∃ i, admitted R (g i 0) (g i 1) (g i 2))
    (col : ∃ j, admitted S (g 0 j) (g 1 j) (g 2 j)) : False := by
  apply no_scaled_grid (H := H) (K := K) (V := V) (W := W) (R := R) (S := S)
    (by decide : 0 < H) (by decide : 0 < V) H14.good V14.good
    ?_ hscale hT pos cells row col
  rw [join_checked]
  decide +kernel

end OMA.WitnessCommonScaleJoin.Seed14

#print axioms OMA.WitnessCommonScaleJoin.Seed14.normalized_checks
#print axioms OMA.WitnessCommonScaleJoin.Seed14.no_grid
