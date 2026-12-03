import Scale133GenusTwo8192P16927RowsPart0
import Scale133GenusTwo8192P16927RowsPart1
import Scale133GenusTwo8192P16927RowsPart2
import Scale133GenusTwo8192P16927RowsPart3
import Scale133GenusTwo8192P16927RowsPart4
import Scale133GenusTwo8192P16927RowsPart5
import Scale133GenusTwo8192P16927RowsPart6
import Scale133GenusTwo8192P16927RowsPart7
import Scale133GenusTwo8192P16927RowsPart8
import Scale133GenusTwo8192P16927RowsPart9
import Scale133GenusTwo8192P16927RowsPart10
import Scale133GenusTwo8192P16927RowsPart11
import Scale133GenusTwo8192P16927RowsPart12
import Scale133GenusTwo8192P16927RowsPart13

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows16927Through1280 : every (D16927.rowTest) 1280=true :=
  block_extend (D16927.rowTest) 0 1280 (by rfl) rows16927Part0

private theorem rows16927Through2560 : every (D16927.rowTest) 2560=true :=
  block_extend (D16927.rowTest) 1280 1280 rows16927Through1280 rows16927Part1

private theorem rows16927Through3840 : every (D16927.rowTest) 3840=true :=
  block_extend (D16927.rowTest) 2560 1280 rows16927Through2560 rows16927Part2

private theorem rows16927Through5120 : every (D16927.rowTest) 5120=true :=
  block_extend (D16927.rowTest) 3840 1280 rows16927Through3840 rows16927Part3

private theorem rows16927Through6400 : every (D16927.rowTest) 6400=true :=
  block_extend (D16927.rowTest) 5120 1280 rows16927Through5120 rows16927Part4

private theorem rows16927Through7680 : every (D16927.rowTest) 7680=true :=
  block_extend (D16927.rowTest) 6400 1280 rows16927Through6400 rows16927Part5

private theorem rows16927Through8960 : every (D16927.rowTest) 8960=true :=
  block_extend (D16927.rowTest) 7680 1280 rows16927Through7680 rows16927Part6

private theorem rows16927Through10240 : every (D16927.rowTest) 10240=true :=
  block_extend (D16927.rowTest) 8960 1280 rows16927Through8960 rows16927Part7

private theorem rows16927Through11520 : every (D16927.rowTest) 11520=true :=
  block_extend (D16927.rowTest) 10240 1280 rows16927Through10240 rows16927Part8

private theorem rows16927Through12800 : every (D16927.rowTest) 12800=true :=
  block_extend (D16927.rowTest) 11520 1280 rows16927Through11520 rows16927Part9

private theorem rows16927Through14080 : every (D16927.rowTest) 14080=true :=
  block_extend (D16927.rowTest) 12800 1280 rows16927Through12800 rows16927Part10

private theorem rows16927Through15360 : every (D16927.rowTest) 15360=true :=
  block_extend (D16927.rowTest) 14080 1280 rows16927Through14080 rows16927Part11

private theorem rows16927Through16640 : every (D16927.rowTest) 16640=true :=
  block_extend (D16927.rowTest) 15360 1280 rows16927Through15360 rows16927Part12

theorem rows16927 : every (D16927.rowTest) 16927=true :=
  block_extend (D16927.rowTest) 16640 287 rows16927Through16640 rows16927Part13

#print axioms rows16927


end OMA.SemiMagicCubes.Scale133Local.High
