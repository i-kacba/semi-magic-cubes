import Scale133GenusTwo8192P16927CubesPart0
import Scale133GenusTwo8192P16927CubesPart1
import Scale133GenusTwo8192P16927CubesPart2
import Scale133GenusTwo8192P16927CubesPart3
import Scale133GenusTwo8192P16927CubesPart4

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes16927Through4096 : every (D16927.cubeTest) 4096=true :=
  block_extend (D16927.cubeTest) 0 4096 (by rfl) cubes16927Part0

private theorem cubes16927Through8192 : every (D16927.cubeTest) 8192=true :=
  block_extend (D16927.cubeTest) 4096 4096 cubes16927Through4096 cubes16927Part1

private theorem cubes16927Through12288 : every (D16927.cubeTest) 12288=true :=
  block_extend (D16927.cubeTest) 8192 4096 cubes16927Through8192 cubes16927Part2

private theorem cubes16927Through16384 : every (D16927.cubeTest) 16384=true :=
  block_extend (D16927.cubeTest) 12288 4096 cubes16927Through12288 cubes16927Part3

theorem cubes16927 : every (D16927.cubeTest) 16927=true :=
  block_extend (D16927.cubeTest) 16384 543 cubes16927Through16384 cubes16927Part4

#print axioms cubes16927


end OMA.SemiMagicCubes.Scale133Local.High
