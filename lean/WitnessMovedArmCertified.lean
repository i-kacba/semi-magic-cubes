import WitnessMovedArm

/-! Exact kernel replay of both orientations of the R50 control. -/

namespace OMA.WitnessMovedArm

open OMA.WitnessReverseHole (atCol cataloguePoints)
open OMA.WitnessCubeClassJoin (Point cubeRat cubeRat_of_cube)
open OMA.WitnessDoubleArm.Control (sample)
open OMA.WitnessRankTwoGap (value)

def geometry (l : Lane) : Bool :=
  decide (0 < gap l ∧
    (atCol l.second l.hi)^3-(atCol l.second l.lo)^3=gap l ∧
    (atCol l.second l.hole)^3-(atCol l.second l.lo)^3=offset l)

theorem aligned : lanes.all geometry = true := by decide +kernel

theorem on_gap {l : Lane} (hl : l ∈ lanes) {p : Point} (hp : p ∈ points l) :
    p.1^3-p.2^3=gap l := by
  apply points_on _ hp
  intro t ht
  have e := of_decide_eq_true (List.all_eq_true.mp aligned l hl)
  simp [marks] at ht
  rcases ht with rfl | rfl
  · simp [value,gap]
  · simpa [value] using e.2.1

def oldAxes : List ℚ := [sample.b^3-sample.a^3,sample.d^3-sample.a^3]

def separate (l : Lane) : Bool := oldAxes.all (fun d => !(cubeRat (gap l/d)))

theorem old_axes_rejected : lanes.all separate=true := by decide +kernel

theorem no_old_scale {l : Lane} (hl : l ∈ lanes) {d : ℚ} (hd : d ∈ oldAxes) :
    ¬ ∃ s : ℚ, s^3=gap l/d := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp old_axes_rejected _ hl) d hd
  rintro ⟨s,hs⟩
  simp [←hs,cubeRat_of_cube] at e

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem no_archive_points : lanes.all (fun l => (cataloguePoints (gap l)).isEmpty) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rows_checked : (labels.map (lane false)).all checked = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem columns_checked : (labels.map (lane true)).all checked = true := by decide +kernel

theorem finite_checked : lanes.all checked = true := by
  change (((labels.map (lane false)) ++ (labels.map (lane true))).all checked) = true
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨rows_checked,columns_checked⟩

theorem no_lift {l : Lane} (hl : l ∈ lanes) {p : Point} (hp : p ∈ points l)
    (he : eligible l p=true) : ¬ ∃ z : ℚ, z^3=ninth l p :=
  no_completion (List.all_eq_true.mp finite_checked l hl) hp he

end OMA.WitnessMovedArm

#print axioms OMA.WitnessMovedArm.aligned
#print axioms OMA.WitnessMovedArm.on_gap
#print axioms OMA.WitnessMovedArm.no_old_scale
#print axioms OMA.WitnessMovedArm.no_archive_points
#print axioms OMA.WitnessMovedArm.rows_checked
#print axioms OMA.WitnessMovedArm.columns_checked
#print axioms OMA.WitnessMovedArm.no_lift

