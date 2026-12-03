import Scale133GenusTwo8192P7393Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes7393_256 : every (D7393.cubeTest) 256=true :=
  block_extend (D7393.cubeTest) 0 256 (by rfl) (by decide +kernel)

private theorem cubes7393_512 : every (D7393.cubeTest) 512=true :=
  block_extend (D7393.cubeTest) 256 256 cubes7393_256 (by decide +kernel)

private theorem cubes7393_768 : every (D7393.cubeTest) 768=true :=
  block_extend (D7393.cubeTest) 512 256 cubes7393_512 (by decide +kernel)

private theorem cubes7393_1024 : every (D7393.cubeTest) 1024=true :=
  block_extend (D7393.cubeTest) 768 256 cubes7393_768 (by decide +kernel)

private theorem cubes7393_1280 : every (D7393.cubeTest) 1280=true :=
  block_extend (D7393.cubeTest) 1024 256 cubes7393_1024 (by decide +kernel)

private theorem cubes7393_1536 : every (D7393.cubeTest) 1536=true :=
  block_extend (D7393.cubeTest) 1280 256 cubes7393_1280 (by decide +kernel)

private theorem cubes7393_1792 : every (D7393.cubeTest) 1792=true :=
  block_extend (D7393.cubeTest) 1536 256 cubes7393_1536 (by decide +kernel)

private theorem cubes7393_2048 : every (D7393.cubeTest) 2048=true :=
  block_extend (D7393.cubeTest) 1792 256 cubes7393_1792 (by decide +kernel)

private theorem cubes7393_2304 : every (D7393.cubeTest) 2304=true :=
  block_extend (D7393.cubeTest) 2048 256 cubes7393_2048 (by decide +kernel)

private theorem cubes7393_2560 : every (D7393.cubeTest) 2560=true :=
  block_extend (D7393.cubeTest) 2304 256 cubes7393_2304 (by decide +kernel)

private theorem cubes7393_2816 : every (D7393.cubeTest) 2816=true :=
  block_extend (D7393.cubeTest) 2560 256 cubes7393_2560 (by decide +kernel)

private theorem cubes7393_3072 : every (D7393.cubeTest) 3072=true :=
  block_extend (D7393.cubeTest) 2816 256 cubes7393_2816 (by decide +kernel)

private theorem cubes7393_3328 : every (D7393.cubeTest) 3328=true :=
  block_extend (D7393.cubeTest) 3072 256 cubes7393_3072 (by decide +kernel)

private theorem cubes7393_3584 : every (D7393.cubeTest) 3584=true :=
  block_extend (D7393.cubeTest) 3328 256 cubes7393_3328 (by decide +kernel)

private theorem cubes7393_3840 : every (D7393.cubeTest) 3840=true :=
  block_extend (D7393.cubeTest) 3584 256 cubes7393_3584 (by decide +kernel)

private theorem cubes7393_4096 : every (D7393.cubeTest) 4096=true :=
  block_extend (D7393.cubeTest) 3840 256 cubes7393_3840 (by decide +kernel)

private theorem cubes7393_4352 : every (D7393.cubeTest) 4352=true :=
  block_extend (D7393.cubeTest) 4096 256 cubes7393_4096 (by decide +kernel)

private theorem cubes7393_4608 : every (D7393.cubeTest) 4608=true :=
  block_extend (D7393.cubeTest) 4352 256 cubes7393_4352 (by decide +kernel)

private theorem cubes7393_4864 : every (D7393.cubeTest) 4864=true :=
  block_extend (D7393.cubeTest) 4608 256 cubes7393_4608 (by decide +kernel)

private theorem cubes7393_5120 : every (D7393.cubeTest) 5120=true :=
  block_extend (D7393.cubeTest) 4864 256 cubes7393_4864 (by decide +kernel)

private theorem cubes7393_5376 : every (D7393.cubeTest) 5376=true :=
  block_extend (D7393.cubeTest) 5120 256 cubes7393_5120 (by decide +kernel)

private theorem cubes7393_5632 : every (D7393.cubeTest) 5632=true :=
  block_extend (D7393.cubeTest) 5376 256 cubes7393_5376 (by decide +kernel)

private theorem cubes7393_5888 : every (D7393.cubeTest) 5888=true :=
  block_extend (D7393.cubeTest) 5632 256 cubes7393_5632 (by decide +kernel)

private theorem cubes7393_6144 : every (D7393.cubeTest) 6144=true :=
  block_extend (D7393.cubeTest) 5888 256 cubes7393_5888 (by decide +kernel)

private theorem cubes7393_6400 : every (D7393.cubeTest) 6400=true :=
  block_extend (D7393.cubeTest) 6144 256 cubes7393_6144 (by decide +kernel)

private theorem cubes7393_6656 : every (D7393.cubeTest) 6656=true :=
  block_extend (D7393.cubeTest) 6400 256 cubes7393_6400 (by decide +kernel)

private theorem cubes7393_6912 : every (D7393.cubeTest) 6912=true :=
  block_extend (D7393.cubeTest) 6656 256 cubes7393_6656 (by decide +kernel)

private theorem cubes7393_7168 : every (D7393.cubeTest) 7168=true :=
  block_extend (D7393.cubeTest) 6912 256 cubes7393_6912 (by decide +kernel)

theorem cubes7393 : every (D7393.cubeTest) 7393=true :=
  block_extend (D7393.cubeTest) 7168 225 cubes7393_7168 (by decide +kernel)

#print axioms cubes7393


end OMA.SemiMagicCubes.Scale133Local.High
