import WholeSquareArrangementMovingCensusPairs

/-! Kernel replay on one orientation of the first mixed pair. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

private theorem check_3_2 : branchPair5 3 2 = [] := by decide +kernel

private theorem check_3_3 : branchPair5 3 3 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_3_4 : branchPair5 3 4 = [] := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_3_12 : branchPair5 3 12 = [] := by cbv

private theorem check_3_7 : branchPair5 3 7 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_3_14 : branchPair5 3 14 = [] := by cbv

private theorem check_3_6 : branchPair5 3 6 = [] := by decide +kernel

theorem branch_3 : branch5 3 = [] := by
  rw [branch5_pairs]
  simp [mixedLabels,check_3_2, check_3_3, check_3_4, check_3_12, check_3_7, check_3_14, check_3_6]

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
