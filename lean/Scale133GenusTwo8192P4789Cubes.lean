import Scale133GenusTwo8192P4789Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes4789_256 : every (D4789.cubeTest) 256=true :=
  block_extend (D4789.cubeTest) 0 256 (by rfl) (by decide +kernel)

private theorem cubes4789_512 : every (D4789.cubeTest) 512=true :=
  block_extend (D4789.cubeTest) 256 256 cubes4789_256 (by decide +kernel)

private theorem cubes4789_768 : every (D4789.cubeTest) 768=true :=
  block_extend (D4789.cubeTest) 512 256 cubes4789_512 (by decide +kernel)

private theorem cubes4789_1024 : every (D4789.cubeTest) 1024=true :=
  block_extend (D4789.cubeTest) 768 256 cubes4789_768 (by decide +kernel)

private theorem cubes4789_1280 : every (D4789.cubeTest) 1280=true :=
  block_extend (D4789.cubeTest) 1024 256 cubes4789_1024 (by decide +kernel)

private theorem cubes4789_1536 : every (D4789.cubeTest) 1536=true :=
  block_extend (D4789.cubeTest) 1280 256 cubes4789_1280 (by decide +kernel)

private theorem cubes4789_1792 : every (D4789.cubeTest) 1792=true :=
  block_extend (D4789.cubeTest) 1536 256 cubes4789_1536 (by decide +kernel)

private theorem cubes4789_2048 : every (D4789.cubeTest) 2048=true :=
  block_extend (D4789.cubeTest) 1792 256 cubes4789_1792 (by decide +kernel)

private theorem cubes4789_2304 : every (D4789.cubeTest) 2304=true :=
  block_extend (D4789.cubeTest) 2048 256 cubes4789_2048 (by decide +kernel)

private theorem cubes4789_2560 : every (D4789.cubeTest) 2560=true :=
  block_extend (D4789.cubeTest) 2304 256 cubes4789_2304 (by decide +kernel)

private theorem cubes4789_2816 : every (D4789.cubeTest) 2816=true :=
  block_extend (D4789.cubeTest) 2560 256 cubes4789_2560 (by decide +kernel)

private theorem cubes4789_3072 : every (D4789.cubeTest) 3072=true :=
  block_extend (D4789.cubeTest) 2816 256 cubes4789_2816 (by decide +kernel)

private theorem cubes4789_3328 : every (D4789.cubeTest) 3328=true :=
  block_extend (D4789.cubeTest) 3072 256 cubes4789_3072 (by decide +kernel)

private theorem cubes4789_3584 : every (D4789.cubeTest) 3584=true :=
  block_extend (D4789.cubeTest) 3328 256 cubes4789_3328 (by decide +kernel)

private theorem cubes4789_3840 : every (D4789.cubeTest) 3840=true :=
  block_extend (D4789.cubeTest) 3584 256 cubes4789_3584 (by decide +kernel)

private theorem cubes4789_4096 : every (D4789.cubeTest) 4096=true :=
  block_extend (D4789.cubeTest) 3840 256 cubes4789_3840 (by decide +kernel)

private theorem cubes4789_4352 : every (D4789.cubeTest) 4352=true :=
  block_extend (D4789.cubeTest) 4096 256 cubes4789_4096 (by decide +kernel)

private theorem cubes4789_4608 : every (D4789.cubeTest) 4608=true :=
  block_extend (D4789.cubeTest) 4352 256 cubes4789_4352 (by decide +kernel)

theorem cubes4789 : every (D4789.cubeTest) 4789=true :=
  block_extend (D4789.cubeTest) 4608 181 cubes4789_4608 (by decide +kernel)

#print axioms cubes4789


end OMA.SemiMagicCubes.Scale133Local.High
