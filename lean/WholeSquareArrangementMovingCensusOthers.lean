import WholeSquareArrangementMovingCensusPairs

/-! Kernel replay on one orientation of the first mixed pair. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

private theorem check_4_2 : branchPair5 4 2 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_4_3 : branchPair5 4 3 = [] := by cbv

private theorem check_4_4 : branchPair5 4 4 = [] := by decide +kernel

private theorem check_4_12 : branchPair5 4 12 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 4000000 in
private theorem check_4_7 : branchPair5 4 7 = [] := by cbv

private theorem check_4_14 : branchPair5 4 14 = [] := by decide +kernel

private theorem check_4_6 : branchPair5 4 6 = [] := by decide +kernel

theorem branch_4 : branch5 4 = [] := by
  rw [branch5_pairs]
  simp [mixedLabels,check_4_2, check_4_3, check_4_4, check_4_12, check_4_7, check_4_14, check_4_6]

private theorem check_6_2 : branchPair5 6 2 = [] := by decide +kernel

private theorem check_6_3 : branchPair5 6 3 = [] := by decide +kernel

private theorem check_6_4 : branchPair5 6 4 = [] := by decide +kernel

private theorem check_6_12 : branchPair5 6 12 = [] := by decide +kernel

private theorem check_6_7 : branchPair5 6 7 = [] := by decide +kernel

private theorem check_6_14 : branchPair5 6 14 = [] := by decide +kernel

private theorem check_6_6 : branchPair5 6 6 = [] := by decide +kernel

theorem branch_6 : branch5 6 = [] := by
  rw [branch5_pairs]
  simp [mixedLabels,check_6_2, check_6_3, check_6_4, check_6_12, check_6_7, check_6_14, check_6_6]

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
