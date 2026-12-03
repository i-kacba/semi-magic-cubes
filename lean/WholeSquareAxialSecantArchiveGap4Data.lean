import WholeSquareAxialSecantArchiveCheck

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck

private def g4_000 : List GapRecord := [
  (26936, [(4,30), (18,32), (66,68)]),
  (90909, [(6,45), (27,48), (99,102)])]
private theorem g4_000Ok : gapBlock 26936 90910 g4_000 = some [2, 2, 2, 2, 0, 0, 2] := by decide +kernel

def decade4Blocks : List GapBlockSpec := [(26936,90910,g4_000)]
private theorem decade4Checks : decade4Blocks.map runSpec =
  [some [2, 2, 2, 2, 0, 0, 2]] := by
  simp only [decade4Blocks, List.map_cons, List.map_nil, runSpec, g4_000Ok]
theorem decade4Counts : decadeCount 10000 decade4Blocks = some [2, 2, 2, 2, 0, 0, 2] := by
  unfold decadeCount
  rw [decade4Checks]
  decide +kernel

end OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck
