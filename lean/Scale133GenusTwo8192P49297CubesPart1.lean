import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cubes49297Part1_256 : every (fun i => D49297.cubeTest (16384+i)) 256=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 0 256 (by rfl) (by decide +kernel)

private theorem cubes49297Part1_512 : every (fun i => D49297.cubeTest (16384+i)) 512=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 256 256 cubes49297Part1_256 (by decide +kernel)

private theorem cubes49297Part1_768 : every (fun i => D49297.cubeTest (16384+i)) 768=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 512 256 cubes49297Part1_512 (by decide +kernel)

private theorem cubes49297Part1_1024 : every (fun i => D49297.cubeTest (16384+i)) 1024=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 768 256 cubes49297Part1_768 (by decide +kernel)

private theorem cubes49297Part1_1280 : every (fun i => D49297.cubeTest (16384+i)) 1280=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 1024 256 cubes49297Part1_1024 (by decide +kernel)

private theorem cubes49297Part1_1536 : every (fun i => D49297.cubeTest (16384+i)) 1536=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 1280 256 cubes49297Part1_1280 (by decide +kernel)

private theorem cubes49297Part1_1792 : every (fun i => D49297.cubeTest (16384+i)) 1792=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 1536 256 cubes49297Part1_1536 (by decide +kernel)

private theorem cubes49297Part1_2048 : every (fun i => D49297.cubeTest (16384+i)) 2048=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 1792 256 cubes49297Part1_1792 (by decide +kernel)

private theorem cubes49297Part1_2304 : every (fun i => D49297.cubeTest (16384+i)) 2304=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 2048 256 cubes49297Part1_2048 (by decide +kernel)

private theorem cubes49297Part1_2560 : every (fun i => D49297.cubeTest (16384+i)) 2560=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 2304 256 cubes49297Part1_2304 (by decide +kernel)

private theorem cubes49297Part1_2816 : every (fun i => D49297.cubeTest (16384+i)) 2816=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 2560 256 cubes49297Part1_2560 (by decide +kernel)

private theorem cubes49297Part1_3072 : every (fun i => D49297.cubeTest (16384+i)) 3072=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 2816 256 cubes49297Part1_2816 (by decide +kernel)

private theorem cubes49297Part1_3328 : every (fun i => D49297.cubeTest (16384+i)) 3328=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 3072 256 cubes49297Part1_3072 (by decide +kernel)

private theorem cubes49297Part1_3584 : every (fun i => D49297.cubeTest (16384+i)) 3584=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 3328 256 cubes49297Part1_3328 (by decide +kernel)

private theorem cubes49297Part1_3840 : every (fun i => D49297.cubeTest (16384+i)) 3840=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 3584 256 cubes49297Part1_3584 (by decide +kernel)

private theorem cubes49297Part1_4096 : every (fun i => D49297.cubeTest (16384+i)) 4096=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 3840 256 cubes49297Part1_3840 (by decide +kernel)

private theorem cubes49297Part1_4352 : every (fun i => D49297.cubeTest (16384+i)) 4352=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 4096 256 cubes49297Part1_4096 (by decide +kernel)

private theorem cubes49297Part1_4608 : every (fun i => D49297.cubeTest (16384+i)) 4608=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 4352 256 cubes49297Part1_4352 (by decide +kernel)

private theorem cubes49297Part1_4864 : every (fun i => D49297.cubeTest (16384+i)) 4864=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 4608 256 cubes49297Part1_4608 (by decide +kernel)

private theorem cubes49297Part1_5120 : every (fun i => D49297.cubeTest (16384+i)) 5120=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 4864 256 cubes49297Part1_4864 (by decide +kernel)

private theorem cubes49297Part1_5376 : every (fun i => D49297.cubeTest (16384+i)) 5376=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 5120 256 cubes49297Part1_5120 (by decide +kernel)

private theorem cubes49297Part1_5632 : every (fun i => D49297.cubeTest (16384+i)) 5632=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 5376 256 cubes49297Part1_5376 (by decide +kernel)

private theorem cubes49297Part1_5888 : every (fun i => D49297.cubeTest (16384+i)) 5888=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 5632 256 cubes49297Part1_5632 (by decide +kernel)

private theorem cubes49297Part1_6144 : every (fun i => D49297.cubeTest (16384+i)) 6144=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 5888 256 cubes49297Part1_5888 (by decide +kernel)

private theorem cubes49297Part1_6400 : every (fun i => D49297.cubeTest (16384+i)) 6400=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 6144 256 cubes49297Part1_6144 (by decide +kernel)

private theorem cubes49297Part1_6656 : every (fun i => D49297.cubeTest (16384+i)) 6656=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 6400 256 cubes49297Part1_6400 (by decide +kernel)

private theorem cubes49297Part1_6912 : every (fun i => D49297.cubeTest (16384+i)) 6912=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 6656 256 cubes49297Part1_6656 (by decide +kernel)

private theorem cubes49297Part1_7168 : every (fun i => D49297.cubeTest (16384+i)) 7168=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 6912 256 cubes49297Part1_6912 (by decide +kernel)

private theorem cubes49297Part1_7424 : every (fun i => D49297.cubeTest (16384+i)) 7424=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 7168 256 cubes49297Part1_7168 (by decide +kernel)

private theorem cubes49297Part1_7680 : every (fun i => D49297.cubeTest (16384+i)) 7680=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 7424 256 cubes49297Part1_7424 (by decide +kernel)

private theorem cubes49297Part1_7936 : every (fun i => D49297.cubeTest (16384+i)) 7936=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 7680 256 cubes49297Part1_7680 (by decide +kernel)

private theorem cubes49297Part1_8192 : every (fun i => D49297.cubeTest (16384+i)) 8192=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 7936 256 cubes49297Part1_7936 (by decide +kernel)

private theorem cubes49297Part1_8448 : every (fun i => D49297.cubeTest (16384+i)) 8448=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 8192 256 cubes49297Part1_8192 (by decide +kernel)

private theorem cubes49297Part1_8704 : every (fun i => D49297.cubeTest (16384+i)) 8704=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 8448 256 cubes49297Part1_8448 (by decide +kernel)

private theorem cubes49297Part1_8960 : every (fun i => D49297.cubeTest (16384+i)) 8960=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 8704 256 cubes49297Part1_8704 (by decide +kernel)

private theorem cubes49297Part1_9216 : every (fun i => D49297.cubeTest (16384+i)) 9216=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 8960 256 cubes49297Part1_8960 (by decide +kernel)

private theorem cubes49297Part1_9472 : every (fun i => D49297.cubeTest (16384+i)) 9472=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 9216 256 cubes49297Part1_9216 (by decide +kernel)

private theorem cubes49297Part1_9728 : every (fun i => D49297.cubeTest (16384+i)) 9728=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 9472 256 cubes49297Part1_9472 (by decide +kernel)

private theorem cubes49297Part1_9984 : every (fun i => D49297.cubeTest (16384+i)) 9984=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 9728 256 cubes49297Part1_9728 (by decide +kernel)

private theorem cubes49297Part1_10240 : every (fun i => D49297.cubeTest (16384+i)) 10240=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 9984 256 cubes49297Part1_9984 (by decide +kernel)

private theorem cubes49297Part1_10496 : every (fun i => D49297.cubeTest (16384+i)) 10496=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 10240 256 cubes49297Part1_10240 (by decide +kernel)

private theorem cubes49297Part1_10752 : every (fun i => D49297.cubeTest (16384+i)) 10752=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 10496 256 cubes49297Part1_10496 (by decide +kernel)

private theorem cubes49297Part1_11008 : every (fun i => D49297.cubeTest (16384+i)) 11008=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 10752 256 cubes49297Part1_10752 (by decide +kernel)

private theorem cubes49297Part1_11264 : every (fun i => D49297.cubeTest (16384+i)) 11264=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 11008 256 cubes49297Part1_11008 (by decide +kernel)

private theorem cubes49297Part1_11520 : every (fun i => D49297.cubeTest (16384+i)) 11520=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 11264 256 cubes49297Part1_11264 (by decide +kernel)

private theorem cubes49297Part1_11776 : every (fun i => D49297.cubeTest (16384+i)) 11776=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 11520 256 cubes49297Part1_11520 (by decide +kernel)

private theorem cubes49297Part1_12032 : every (fun i => D49297.cubeTest (16384+i)) 12032=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 11776 256 cubes49297Part1_11776 (by decide +kernel)

private theorem cubes49297Part1_12288 : every (fun i => D49297.cubeTest (16384+i)) 12288=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 12032 256 cubes49297Part1_12032 (by decide +kernel)

private theorem cubes49297Part1_12544 : every (fun i => D49297.cubeTest (16384+i)) 12544=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 12288 256 cubes49297Part1_12288 (by decide +kernel)

private theorem cubes49297Part1_12800 : every (fun i => D49297.cubeTest (16384+i)) 12800=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 12544 256 cubes49297Part1_12544 (by decide +kernel)

private theorem cubes49297Part1_13056 : every (fun i => D49297.cubeTest (16384+i)) 13056=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 12800 256 cubes49297Part1_12800 (by decide +kernel)

private theorem cubes49297Part1_13312 : every (fun i => D49297.cubeTest (16384+i)) 13312=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 13056 256 cubes49297Part1_13056 (by decide +kernel)

private theorem cubes49297Part1_13568 : every (fun i => D49297.cubeTest (16384+i)) 13568=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 13312 256 cubes49297Part1_13312 (by decide +kernel)

private theorem cubes49297Part1_13824 : every (fun i => D49297.cubeTest (16384+i)) 13824=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 13568 256 cubes49297Part1_13568 (by decide +kernel)

private theorem cubes49297Part1_14080 : every (fun i => D49297.cubeTest (16384+i)) 14080=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 13824 256 cubes49297Part1_13824 (by decide +kernel)

private theorem cubes49297Part1_14336 : every (fun i => D49297.cubeTest (16384+i)) 14336=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 14080 256 cubes49297Part1_14080 (by decide +kernel)

private theorem cubes49297Part1_14592 : every (fun i => D49297.cubeTest (16384+i)) 14592=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 14336 256 cubes49297Part1_14336 (by decide +kernel)

private theorem cubes49297Part1_14848 : every (fun i => D49297.cubeTest (16384+i)) 14848=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 14592 256 cubes49297Part1_14592 (by decide +kernel)

private theorem cubes49297Part1_15104 : every (fun i => D49297.cubeTest (16384+i)) 15104=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 14848 256 cubes49297Part1_14848 (by decide +kernel)

private theorem cubes49297Part1_15360 : every (fun i => D49297.cubeTest (16384+i)) 15360=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 15104 256 cubes49297Part1_15104 (by decide +kernel)

private theorem cubes49297Part1_15616 : every (fun i => D49297.cubeTest (16384+i)) 15616=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 15360 256 cubes49297Part1_15360 (by decide +kernel)

private theorem cubes49297Part1_15872 : every (fun i => D49297.cubeTest (16384+i)) 15872=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 15616 256 cubes49297Part1_15616 (by decide +kernel)

private theorem cubes49297Part1_16128 : every (fun i => D49297.cubeTest (16384+i)) 16128=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 15872 256 cubes49297Part1_15872 (by decide +kernel)

theorem cubes49297Part1 : every (fun i => D49297.cubeTest (16384+i)) 16384=true :=
  block_extend (fun i => D49297.cubeTest (16384+i)) 16128 256 cubes49297Part1_16128 (by decide +kernel)

#print axioms cubes49297Part1


end OMA.SemiMagicCubes.Scale133Local.High
