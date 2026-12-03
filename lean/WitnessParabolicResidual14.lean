import WitnessParabolicResidual
import WitnessCoupledStepRatios14

/-! All marked tangent operations on the two axes of R40 system 14. -/

namespace OMA.WitnessParabolicResidual.Seed14

open OMA.WitnessParabolicResidual
open OMA.WitnessCoupledStepRatios (Key roster common baseKeys grid values allowed inside no_completion lift squareScale shapeScale)
open OMA.WitnessCoupledStepRatios.Seed14 (H K V W baseline)
open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow)

def r₀ : Key := (56,37)
def r₁ : Key := (32,7)
def s₀ : Key := (217891,35217)
def s₁ : Key := (193903,15093)

theorem row_scope :
    (markedOperations H K r₀ r₁).length=8 ∧
    (markedOperations H K r₀ r₁).all (fun op => decide (wellFormed H K op))=true ∧
    (generated H K (mark H K r₀) (mark H K r₁)).length=4 ∧
    newKeys H K r₀ r₁ = [(155068183096928,37096264054693),(1269778208,1721292559),(535612862326616,377679215264977),(17706165512,881843731)] := by
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed14.row_scope

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem row_scales : normalizedScales H K (newKeys H K r₀ r₁) =
    [((155068183096928,37096264054693),4040506458987912234989236585509757927614199303453554507/1339692298667407462240397097776634695177233),
      ((535612862326616,377679215264977),667863111322013712881606775705502809934080263447376307479111/2264210126368145053050581372574229710200745799)] := by
  rw [row_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed14.row_scales

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem row_no_lift : roster H K (newKeys H K r₀ r₁) = [] := by
  rw [row_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed14.row_no_lift

theorem row_fresh :
    (newKeys H K r₀ r₁).all (fun k => decide (¬ inside k ∧ k≠r₀ ∧ k≠r₁))=true ∧
    (normalizedScales H K (newKeys H K r₀ r₁)).all (fun (_,τ) =>
      decide (τ≠normalizedScale H K r₀ ∧ τ≠normalizedScale H K r₁))=true := by
  rw [row_scales,row_scope.2.2.2]
  decide +kernel

theorem row_roster : roster H K (extended H K r₀ r₁) = [38571^3,159315^3] := by
  rw [roster_extended,row_no_lift]
  decide +kernel

theorem col_scope :
    (markedOperations V W s₀ s₁).length=8 ∧
    (markedOperations V W s₀ s₁).all (fun op => decide (wellFormed V W op))=true ∧
    (generated V W (mark V W s₀) (mark V W s₁)).length=4 ∧
    newKeys V W s₀ s₁ = [(176050903383175890566727199729,57483359692269897910126977387),(157935806370557105667709,44240708801296778103567),(5799394739989358254865995936867,2673559468644859532153993186961),(9413462422504599506750407,254501333662960126908477)] := by
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed14.col_scope

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem col_scales : normalizedScales V W (newKeys V W s₀ s₁) =
    [((176050903383175890566727199729,57483359692269897910126977387),3685454875088766070738162489574170920660751345245113982338649063313487492165749840559482583437399919951924136/1182753211323612848757075557380158061642112681797859936370807112127927079543942846082048297273),
      ((157935806370557105667709,44240708801296778103567),121357845812711428822150852949063163171799683156391477552713544419864/61870558861580369623319864229594605950872054367969447),
      ((9413462422504599506750407,254501333662960126908477),2479702966910601741132582628465143663012120754116983870024899805175432/15060840611005100391966442126604699200933350014363850315481)] := by
  rw [col_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed14.col_scales

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem col_no_lift : roster V W (newKeys V W s₀ s₁) = [] := by
  rw [col_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed14.col_no_lift

theorem col_fresh :
    (newKeys V W s₀ s₁).all (fun k => decide (¬ inside k ∧ k≠s₀ ∧ k≠s₁))=true ∧
    (normalizedScales V W (newKeys V W s₀ s₁)).all (fun (_,τ) =>
      decide (τ≠normalizedScale V W s₀ ∧ τ≠normalizedScale V W s₁))=true := by
  rw [col_scales,col_scope.2.2.2]
  decide +kernel

theorem col_roster : roster V W (extended V W s₀ s₁) = [100620^3,194532^3] := by
  rw [roster_extended,col_no_lift]
  decide +kernel

theorem joined : common H K V W (extended H K r₀ r₁) (extended V W s₀ s₁) = [baseline] := by
  simp only [common,baseKeys,row_roster,col_roster]
  decide +kernel

theorem no_grid {T : ℚ} (hT : 0 < T) {g : Fin 3 → Fin 3 → ℚ}
    (pos : ∀ i j, 0 < g i j) (cells : ∀ i j, g i j^3=grid H K V W T i j)
    (row : ∃ i, allowed (extended H K r₀ r₁) (g i 0) (g i 1) (g i 2))
    (col : ∃ j, allowed (extended V W s₀ s₁) (g 0 j) (g 1 j) (g 2 j)) : False := by
  apply no_completion (by decide : 0 < H) (by decide : 0 < V) ?_ hT pos cells row col
  rw [joined]
  decide +kernel

end OMA.WitnessParabolicResidual.Seed14

#print axioms OMA.WitnessParabolicResidual.Seed14.row_fresh
#print axioms OMA.WitnessParabolicResidual.Seed14.col_fresh
#print axioms OMA.WitnessParabolicResidual.Seed14.row_roster
#print axioms OMA.WitnessParabolicResidual.Seed14.col_roster
#print axioms OMA.WitnessParabolicResidual.Seed14.joined
#print axioms OMA.WitnessParabolicResidual.Seed14.no_grid
