import Scale133GenusTwo8192P49297CubesPart0
import Scale133GenusTwo8192P49297CubesPart1
import Scale133GenusTwo8192P49297CubesPart2
import Scale133GenusTwo8192P49297CubesPart3

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes49297Through16384 : every (D49297.cubeTest) 16384=true :=
  block_extend (D49297.cubeTest) 0 16384 (by rfl) cubes49297Part0

private theorem cubes49297Through32768 : every (D49297.cubeTest) 32768=true :=
  block_extend (D49297.cubeTest) 16384 16384 cubes49297Through16384 cubes49297Part1

private theorem cubes49297Through49152 : every (D49297.cubeTest) 49152=true :=
  block_extend (D49297.cubeTest) 32768 16384 cubes49297Through32768 cubes49297Part2

theorem cubes49297 : every (D49297.cubeTest) 49297=true :=
  block_extend (D49297.cubeTest) 49152 145 cubes49297Through49152 cubes49297Part3

#print axioms cubes49297


end OMA.SemiMagicCubes.Scale133Local.High
