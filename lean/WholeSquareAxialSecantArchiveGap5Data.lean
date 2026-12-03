import WholeSquareAxialSecantArchiveCheck

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck

private def g5_000 : List GapRecord := [
  (152551, [(17,54), (24,55), (225,226)]),
  (205352, [(3,59), (22,60), (184,186)]),
  (215488, [(8,60), (36,64), (132,136)]),
  (420875, [(10,75), (45,80), (165,170)]),
  (622232, [(24,86), (76,102), (157,165)]),
  (625177, [(47,90), (66,97), (456,457)]),
  (727272, [(12,90), (54,96), (198,204)]),
  (754299, [(29,92), (60,99), (288,291)]),
  (757701, [(36,93), (99,120), (163,172)]),
  (845208, [(23,95), (60,102), (116,134)])]
private theorem g5_000Ok : gapBlock 152551 845209 g5_000 = some [10, 10, 8, 8, 0, 2, 10] := by decide +kernel

def decade5Blocks : List GapBlockSpec := [(152551,845209,g5_000)]
private theorem decade5Checks : decade5Blocks.map runSpec =
  [some [10, 10, 8, 8, 0, 2, 10]] := by
  simp only [decade5Blocks, List.map_cons, List.map_nil, runSpec, g5_000Ok]
theorem decade5Counts : decadeCount 100000 decade5Blocks = some [10, 10, 8, 8, 0, 2, 10] := by
  unfold decadeCount
  rw [decade5Checks]
  decide +kernel

end OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck
