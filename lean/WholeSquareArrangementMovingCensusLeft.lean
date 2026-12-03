import WholeSquareArrangementMovingCensusPairs

/-! Kernel replay on one orientation of the first mixed pair. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

private theorem check_2_2 : branchPair5 2 2 = [] := by decide +kernel

private theorem check_2_3 : branchPair5 2 3 = [] := by decide +kernel

private theorem check_2_4 : branchPair5 2 4 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_2_12 : branchPair5 2 12 = [] := by cbv

private theorem check_2_7 : branchPair5 2 7 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_2_14 : branchPair5 2 14 = [] := by cbv

private theorem check_2_6 : branchPair5 2 6 = [] := by decide +kernel

theorem branch_2 : branch5 2 = [] := by
  rw [branch5_pairs]
  simp [mixedLabels,check_2_2, check_2_3, check_2_4, check_2_12, check_2_7, check_2_14, check_2_6]

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
