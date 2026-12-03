import Scale133GenusTwo8192P1999Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes1999_256 : every (D1999.cubeTest) 256=true :=
  block_extend (D1999.cubeTest) 0 256 (by rfl) (by decide +kernel)

private theorem cubes1999_512 : every (D1999.cubeTest) 512=true :=
  block_extend (D1999.cubeTest) 256 256 cubes1999_256 (by decide +kernel)

private theorem cubes1999_768 : every (D1999.cubeTest) 768=true :=
  block_extend (D1999.cubeTest) 512 256 cubes1999_512 (by decide +kernel)

private theorem cubes1999_1024 : every (D1999.cubeTest) 1024=true :=
  block_extend (D1999.cubeTest) 768 256 cubes1999_768 (by decide +kernel)

private theorem cubes1999_1280 : every (D1999.cubeTest) 1280=true :=
  block_extend (D1999.cubeTest) 1024 256 cubes1999_1024 (by decide +kernel)

private theorem cubes1999_1536 : every (D1999.cubeTest) 1536=true :=
  block_extend (D1999.cubeTest) 1280 256 cubes1999_1280 (by decide +kernel)

private theorem cubes1999_1792 : every (D1999.cubeTest) 1792=true :=
  block_extend (D1999.cubeTest) 1536 256 cubes1999_1536 (by decide +kernel)

theorem cubes1999 : every (D1999.cubeTest) 1999=true :=
  block_extend (D1999.cubeTest) 1792 207 cubes1999_1792 (by decide +kernel)

#print axioms cubes1999


end OMA.SemiMagicCubes.Scale133Local.High
