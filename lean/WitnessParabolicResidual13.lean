import WitnessParabolicResidual
import WitnessCoupledStepRatios13

/-! All marked tangent operations on the two axes of R40 system 13. -/

namespace OMA.WitnessParabolicResidual.Seed13

open OMA.WitnessParabolicResidual
open OMA.WitnessCoupledStepRatios (Key roster common baseKeys grid values allowed inside no_completion lift squareScale shapeScale)
open OMA.WitnessCoupledStepRatios.Seed13 (H K V W baseline)
open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow)

def r₀ : Key := (228,31)
def r₁ : Key := (192,7)
def s₀ : Key := (4773,91)
def s₁ : Key := (4329,7)

theorem row_scope :
    (markedOperations H K r₀ r₁).length=8 ∧
    (markedOperations H K r₀ r₁).all (fun op => decide (wellFormed H K op))=true ∧
    (generated H K (mark H K r₀) (mark H K r₁)).length=4 ∧
    newKeys H K r₀ r₁ = [(211069360346628,51324657712759),(4647188196,1362316891),(5807898010821108,2178950128357639),(283891491828,614468431)] := by
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed13.row_scope

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem row_scales : normalizedScales H K (newKeys H K r₀ r₁) =
    [((211069360346628,51324657712759),339884664625433232538719271492609300584132772315571725/5645897878969751147441376518868979805030097061)] := by
  rw [row_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed13.row_scales

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem row_no_lift : roster H K (newKeys H K r₀ r₁) = [] := by
  rw [row_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed13.row_no_lift

theorem row_fresh :
    (newKeys H K r₀ r₁).all (fun k => decide (¬ inside k ∧ k≠r₀ ∧ k≠r₁))=true ∧
    (normalizedScales H K (newKeys H K r₀ r₁)).all (fun (_,τ) =>
      decide (τ≠normalizedScale H K r₀ ∧ τ≠normalizedScale H K r₁))=true := by
  rw [row_scales,row_scope.2.2.2]
  decide +kernel

theorem row_roster : roster H K (extended H K r₀ r₁) = [203^3,644^3] := by
  rw [roster_extended,row_no_lift]
  decide +kernel

theorem col_scope :
    (markedOperations V W s₀ s₁).length=8 ∧
    (markedOperations V W s₀ s₁).all (fun op => decide (wellFormed V W op))=true ∧
    (generated V W (mark V W s₀) (mark V W s₁)).length=4 ∧
    newKeys V W s₀ s₁ = [(272958081056920361127,19038939061147288297),(285259909791531,15006535359781),(1340747912145735537357,61840400227424760067),(1805332518851601,6046251749503)] := by
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed13.col_scope

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem col_scales : normalizedScales V W (newKeys V W s₀ s₁) =
    [((1805332518851601,6046251749503),422238387061253204854682339796759651603130587/4451035991224564901041670006539287412807)] := by
  rw [col_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed13.col_scales

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem col_no_lift : roster V W (newKeys V W s₀ s₁) = [] := by
  rw [col_scope.2.2.2]
  decide +kernel

#print axioms OMA.WitnessParabolicResidual.Seed13.col_no_lift

theorem col_fresh :
    (newKeys V W s₀ s₁).all (fun k => decide (¬ inside k ∧ k≠s₀ ∧ k≠s₁))=true ∧
    (normalizedScales V W (newKeys V W s₀ s₁)).all (fun (_,τ) =>
      decide (τ≠normalizedScale V W s₀ ∧ τ≠normalizedScale V W s₁))=true := by
  rw [col_scales,col_scope.2.2.2]
  decide +kernel

theorem col_roster : roster V W (extended V W s₀ s₁) = [420^3,2016^3] := by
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

def transfer : Prop :=
  ∀ k ∈ newKeys H K r₀ r₁, ∀ τ, squareScale H K k=some τ → ∃ t : ℚ, t^3=τ

theorem scale_transfer_false : (roster H K [r₀,r₁]).length=2 ∧ ¬ transfer := by
  refine ⟨by decide +kernel,?_⟩
  intro h
  let k : Key := (211069360346628,51324657712759)
  have hm : k ∈ newKeys H K r₀ r₁ := by rw [row_scope.2.2.2]; simp [k]
  have hs : squareScale H K k=some (shapeScale H K k) := by decide +kernel
  obtain ⟨t,ht⟩ := h k hm _ hs
  have hl : lift H K k=some ((OMA.WitnessCoupledStepRatios.shapeBase H K k)^3*shapeScale H K k) := by
    simp [lift,hs,←ht,cubeRat_pow]
  have hr : _ ∈ roster H K (newKeys H K r₀ r₁) := List.mem_filterMap.mpr ⟨k,hm,hl⟩
  rw [row_no_lift] at hr
  exact List.not_mem_nil hr

end OMA.WitnessParabolicResidual.Seed13

#print axioms OMA.WitnessParabolicResidual.Seed13.row_fresh
#print axioms OMA.WitnessParabolicResidual.Seed13.col_fresh
#print axioms OMA.WitnessParabolicResidual.Seed13.row_roster
#print axioms OMA.WitnessParabolicResidual.Seed13.col_roster
#print axioms OMA.WitnessParabolicResidual.Seed13.joined
#print axioms OMA.WitnessParabolicResidual.Seed13.no_grid
#print axioms OMA.WitnessParabolicResidual.Seed13.scale_transfer_false
