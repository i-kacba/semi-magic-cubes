import WholeSquareAxialSecantArchiveGridData
import WholeSquareAxialSecantArchiveGap3Data
import WholeSquareAxialSecantArchiveGap4Data
import WholeSquareAxialSecantArchiveGap5Data
import WholeSquareAxialSecantArchiveGap6Data
import WholeSquareAxialSecantArchiveGap7Data
import WholeSquareAxialSecantArchiveGap8Data
import WholeSquareAxialSecantArchiveGap9Data
import WholeSquareAxialSecantArchiveGap10Data
import WholeSquareAxialSecantArchiveGap11Data
import WholeSquareAxialSecantArchiveGap12Data

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck

theorem fullCounts : combine 7 [decadeCount 1000 decade3Blocks, decadeCount 10000 decade4Blocks, decadeCount 100000 decade5Blocks, decadeCount 1000000 decade6Blocks, decadeCount 10000000 decade7Blocks, decadeCount 100000000 decade8Blocks, decadeCount 1000000000 decade9Blocks, decadeCount 10000000000 decade10Blocks, decadeCount 100000000000 decade11Blocks, decadeCount 1000000000000 decade12Blocks] = some [19553, 21590, 14888, 14346, 534, 4673, 21590] := by
  rw [decade3Counts, decade4Counts, decade5Counts, decade6Counts, decade7Counts, decade8Counts, decade9Counts, decade10Counts, decade11Counts, decade12Counts]
  decide +kernel
#print axioms fullCounts

theorem belowTenBillionCounts : combine 7 [decadeCount 1000 decade3Blocks, decadeCount 10000 decade4Blocks, decadeCount 100000 decade5Blocks, decadeCount 1000000 decade6Blocks, decadeCount 10000000 decade7Blocks, decadeCount 100000000 decade8Blocks, decadeCount 1000000000 decade9Blocks] = some [1037, 1148, 791, 760, 31, 246, 1148] := by
  rw [decade3Counts, decade4Counts, decade5Counts, decade6Counts, decade7Counts, decade8Counts, decade9Counts]
  decide +kernel
#print axioms belowTenBillionCounts

theorem sampleChecks : (rankCheck 152551 [(17,54), (24,55), (225,226)] [(7,1), (19,1), (31,1), (37,1)] [(5,3,[1, 0, 0]), (17,7,[0, 0, 1]), (29,10,[1, 1, 0])] &&
    rankCheck 1147627 [(72,115), (165,178), (618,619)] [(13,1), (43,1), (2053,1)] [(5,2,[0, 0, 1]), (7,5,[1, 1, 1]), (7,6,[1, 0, 1])] &&
    rankCheck 22910797 [(62,285), (243,334), (2763,2764)] [(7,1), (13,1), (223,1), (1129,1)] [(5,2,[0, 1, 1]), (11,3,[1, 1, 0]), (17,14,[1, 0, 0])] &&
    rankCheck 442245349 [(59,762), (176,765), (699,922)] [(7,1), (13,1), (19,1), (31,1), (37,1), (223,1)] [(5,3,[1, 0, 1]), (11,5,[1, 0, 0]), (23,16,[0, 1, 0])] &&
    rankCheck 1066365937 [(330,1033), (1074,1321), (1191,1402)] [(7,1), (13,1), (19,1), (37,1), (79,1), (211,1)] [(11,9,[0, 0, 1]), (17,14,[1, 1, 1]), (41,6,[0, 1, 0])] &&
    rankCheck 11313777601 [(674,2265), (1727,2544), (2780,3201)] [(7,1), (19,1), (37,1), (43,1), (127,1), (421,1)] [(5,3,[0, 1, 0]), (17,5,[0, 1, 1]), (41,15,[1, 0, 0])] &&
    rankCheck 102708324901 [(387,4684), (8195,8676), (12452,12669)] [(7,1), (13,1), (31,1), (37,1), (229,1), (4297,1)] [(5,3,[1, 0, 1]), (23,9,[0, 1, 1]), (43,8,[0, 0, 1])] &&
    rankCheck 1087744903687 [(1217,10290), (6705,11158), (41348,41559)] [(13,1), (19,1), (43,1), (61,1), (73,1), (109,1), (211,1)] [(5,2,[0, 0, 1]), (17,5,[0, 1, 0]), (41,29,[1, 0, 1])]) = true := by decide +kernel
#print axioms sampleChecks

end OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck
