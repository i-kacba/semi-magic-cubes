import WholeSquareArrangementMovingCensusPairs

/-! Kernel replay on one orientation of the first mixed pair. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

private theorem check_2 : branchPair5 7 2 = [] := by decide +kernel

private theorem check_3 : branchPair5 7 3 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_4 : branchPair5 7 4 = [] := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_12 : branchPair5 7 12 = [] := by cbv

private theorem check_7 : branchPair5 7 7 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_14 : branchPair5 7 14 = [firstProfile] := by cbv

private theorem check_6 : branchPair5 7 6 = [] := by decide +kernel

theorem branch_7 : branch5 7 = [firstProfile] := by
  rw [branch5_pairs]
  simp [mixedLabels,check_2,check_3,check_4,check_12,check_7,check_14,check_6]

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
