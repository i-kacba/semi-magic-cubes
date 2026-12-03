import WholeSquareArrangementMovingCensusPairs

/-! Kernel replay on one orientation of the first mixed pair. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_12_2 : branchPair5 12 2 = [] := by cbv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_12_3 : branchPair5 12 3 = [] := by cbv

private theorem check_12_4 : branchPair5 12 4 = [] := by decide +kernel

private theorem check_12_12 : branchPair5 12 12 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_12_7 : branchPair5 12 7 = [] := by cbv

private theorem check_12_14 : branchPair5 12 14 = [] := by decide +kernel

private theorem check_12_6 : branchPair5 12 6 = [] := by decide +kernel

theorem branch_12 : branch5 12 = [] := by
  rw [branch5_pairs]
  simp [mixedLabels,check_12_2, check_12_3, check_12_4, check_12_12, check_12_7, check_12_14, check_12_6]

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
