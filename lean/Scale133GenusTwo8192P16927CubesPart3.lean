import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes16927Part3_256 : every (fun i => D16927.cubeTest (12288+i)) 256=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 0 256 (by rfl) (by decide +kernel)

private theorem cubes16927Part3_512 : every (fun i => D16927.cubeTest (12288+i)) 512=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 256 256 cubes16927Part3_256 (by decide +kernel)

private theorem cubes16927Part3_768 : every (fun i => D16927.cubeTest (12288+i)) 768=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 512 256 cubes16927Part3_512 (by decide +kernel)

private theorem cubes16927Part3_1024 : every (fun i => D16927.cubeTest (12288+i)) 1024=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 768 256 cubes16927Part3_768 (by decide +kernel)

private theorem cubes16927Part3_1280 : every (fun i => D16927.cubeTest (12288+i)) 1280=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 1024 256 cubes16927Part3_1024 (by decide +kernel)

private theorem cubes16927Part3_1536 : every (fun i => D16927.cubeTest (12288+i)) 1536=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 1280 256 cubes16927Part3_1280 (by decide +kernel)

private theorem cubes16927Part3_1792 : every (fun i => D16927.cubeTest (12288+i)) 1792=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 1536 256 cubes16927Part3_1536 (by decide +kernel)

private theorem cubes16927Part3_2048 : every (fun i => D16927.cubeTest (12288+i)) 2048=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 1792 256 cubes16927Part3_1792 (by decide +kernel)

private theorem cubes16927Part3_2304 : every (fun i => D16927.cubeTest (12288+i)) 2304=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 2048 256 cubes16927Part3_2048 (by decide +kernel)

private theorem cubes16927Part3_2560 : every (fun i => D16927.cubeTest (12288+i)) 2560=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 2304 256 cubes16927Part3_2304 (by decide +kernel)

private theorem cubes16927Part3_2816 : every (fun i => D16927.cubeTest (12288+i)) 2816=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 2560 256 cubes16927Part3_2560 (by decide +kernel)

private theorem cubes16927Part3_3072 : every (fun i => D16927.cubeTest (12288+i)) 3072=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 2816 256 cubes16927Part3_2816 (by decide +kernel)

private theorem cubes16927Part3_3328 : every (fun i => D16927.cubeTest (12288+i)) 3328=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 3072 256 cubes16927Part3_3072 (by decide +kernel)

private theorem cubes16927Part3_3584 : every (fun i => D16927.cubeTest (12288+i)) 3584=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 3328 256 cubes16927Part3_3328 (by decide +kernel)

private theorem cubes16927Part3_3840 : every (fun i => D16927.cubeTest (12288+i)) 3840=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 3584 256 cubes16927Part3_3584 (by decide +kernel)

theorem cubes16927Part3 : every (fun i => D16927.cubeTest (12288+i)) 4096=true :=
  block_extend (fun i => D16927.cubeTest (12288+i)) 3840 256 cubes16927Part3_3840 (by decide +kernel)

#print axioms cubes16927Part3


end OMA.SemiMagicCubes.Scale133Local.High
