import WholeSquareAxialSecantArchiveCheck

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck

private def g3_000 : List GapRecord := [
  (3367, [(2,15), (9,16), (33,34)])]
private theorem g3_000Ok : gapBlock 3367 3368 g3_000 = some [1, 1, 1, 1, 0, 0, 1] := by decide +kernel

def decade3Blocks : List GapBlockSpec := [(3367,3368,g3_000)]
private theorem decade3Checks : decade3Blocks.map runSpec =
  [some [1, 1, 1, 1, 0, 0, 1]] := by
  simp only [decade3Blocks, List.map_cons, List.map_nil, runSpec, g3_000Ok]
theorem decade3Counts : decadeCount 1000 decade3Blocks = some [1, 1, 1, 1, 0, 0, 1] := by
  unfold decadeCount
  rw [decade3Checks]
  decide +kernel

end OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck
