import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows16927Part11_32 : every (fun i => D16927.rowTest (14080+i)) 32=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 0 32 (by rfl) (by decide +kernel)

private theorem rows16927Part11_64 : every (fun i => D16927.rowTest (14080+i)) 64=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 32 32 rows16927Part11_32 (by decide +kernel)

private theorem rows16927Part11_96 : every (fun i => D16927.rowTest (14080+i)) 96=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 64 32 rows16927Part11_64 (by decide +kernel)

private theorem rows16927Part11_128 : every (fun i => D16927.rowTest (14080+i)) 128=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 96 32 rows16927Part11_96 (by decide +kernel)

private theorem rows16927Part11_160 : every (fun i => D16927.rowTest (14080+i)) 160=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 128 32 rows16927Part11_128 (by decide +kernel)

private theorem rows16927Part11_192 : every (fun i => D16927.rowTest (14080+i)) 192=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 160 32 rows16927Part11_160 (by decide +kernel)

private theorem rows16927Part11_224 : every (fun i => D16927.rowTest (14080+i)) 224=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 192 32 rows16927Part11_192 (by decide +kernel)

private theorem rows16927Part11_256 : every (fun i => D16927.rowTest (14080+i)) 256=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 224 32 rows16927Part11_224 (by decide +kernel)

private theorem rows16927Part11_288 : every (fun i => D16927.rowTest (14080+i)) 288=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 256 32 rows16927Part11_256 (by decide +kernel)

private theorem rows16927Part11_320 : every (fun i => D16927.rowTest (14080+i)) 320=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 288 32 rows16927Part11_288 (by decide +kernel)

private theorem rows16927Part11_352 : every (fun i => D16927.rowTest (14080+i)) 352=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 320 32 rows16927Part11_320 (by decide +kernel)

private theorem rows16927Part11_384 : every (fun i => D16927.rowTest (14080+i)) 384=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 352 32 rows16927Part11_352 (by decide +kernel)

private theorem rows16927Part11_416 : every (fun i => D16927.rowTest (14080+i)) 416=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 384 32 rows16927Part11_384 (by decide +kernel)

private theorem rows16927Part11_448 : every (fun i => D16927.rowTest (14080+i)) 448=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 416 32 rows16927Part11_416 (by decide +kernel)

private theorem rows16927Part11_480 : every (fun i => D16927.rowTest (14080+i)) 480=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 448 32 rows16927Part11_448 (by decide +kernel)

private theorem rows16927Part11_512 : every (fun i => D16927.rowTest (14080+i)) 512=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 480 32 rows16927Part11_480 (by decide +kernel)

private theorem rows16927Part11_544 : every (fun i => D16927.rowTest (14080+i)) 544=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 512 32 rows16927Part11_512 (by decide +kernel)

private theorem rows16927Part11_576 : every (fun i => D16927.rowTest (14080+i)) 576=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 544 32 rows16927Part11_544 (by decide +kernel)

private theorem rows16927Part11_608 : every (fun i => D16927.rowTest (14080+i)) 608=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 576 32 rows16927Part11_576 (by decide +kernel)

private theorem rows16927Part11_640 : every (fun i => D16927.rowTest (14080+i)) 640=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 608 32 rows16927Part11_608 (by decide +kernel)

private theorem rows16927Part11_672 : every (fun i => D16927.rowTest (14080+i)) 672=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 640 32 rows16927Part11_640 (by decide +kernel)

private theorem rows16927Part11_704 : every (fun i => D16927.rowTest (14080+i)) 704=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 672 32 rows16927Part11_672 (by decide +kernel)

private theorem rows16927Part11_736 : every (fun i => D16927.rowTest (14080+i)) 736=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 704 32 rows16927Part11_704 (by decide +kernel)

private theorem rows16927Part11_768 : every (fun i => D16927.rowTest (14080+i)) 768=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 736 32 rows16927Part11_736 (by decide +kernel)

private theorem rows16927Part11_800 : every (fun i => D16927.rowTest (14080+i)) 800=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 768 32 rows16927Part11_768 (by decide +kernel)

private theorem rows16927Part11_832 : every (fun i => D16927.rowTest (14080+i)) 832=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 800 32 rows16927Part11_800 (by decide +kernel)

private theorem rows16927Part11_864 : every (fun i => D16927.rowTest (14080+i)) 864=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 832 32 rows16927Part11_832 (by decide +kernel)

private theorem rows16927Part11_896 : every (fun i => D16927.rowTest (14080+i)) 896=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 864 32 rows16927Part11_864 (by decide +kernel)

private theorem rows16927Part11_928 : every (fun i => D16927.rowTest (14080+i)) 928=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 896 32 rows16927Part11_896 (by decide +kernel)

private theorem rows16927Part11_960 : every (fun i => D16927.rowTest (14080+i)) 960=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 928 32 rows16927Part11_928 (by decide +kernel)

private theorem rows16927Part11_992 : every (fun i => D16927.rowTest (14080+i)) 992=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 960 32 rows16927Part11_960 (by decide +kernel)

private theorem rows16927Part11_1024 : every (fun i => D16927.rowTest (14080+i)) 1024=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 992 32 rows16927Part11_992 (by decide +kernel)

private theorem rows16927Part11_1056 : every (fun i => D16927.rowTest (14080+i)) 1056=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1024 32 rows16927Part11_1024 (by decide +kernel)

private theorem rows16927Part11_1088 : every (fun i => D16927.rowTest (14080+i)) 1088=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1056 32 rows16927Part11_1056 (by decide +kernel)

private theorem rows16927Part11_1120 : every (fun i => D16927.rowTest (14080+i)) 1120=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1088 32 rows16927Part11_1088 (by decide +kernel)

private theorem rows16927Part11_1152 : every (fun i => D16927.rowTest (14080+i)) 1152=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1120 32 rows16927Part11_1120 (by decide +kernel)

private theorem rows16927Part11_1184 : every (fun i => D16927.rowTest (14080+i)) 1184=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1152 32 rows16927Part11_1152 (by decide +kernel)

private theorem rows16927Part11_1216 : every (fun i => D16927.rowTest (14080+i)) 1216=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1184 32 rows16927Part11_1184 (by decide +kernel)

private theorem rows16927Part11_1248 : every (fun i => D16927.rowTest (14080+i)) 1248=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1216 32 rows16927Part11_1216 (by decide +kernel)

theorem rows16927Part11 : every (fun i => D16927.rowTest (14080+i)) 1280=true :=
  block_extend (fun i => D16927.rowTest (14080+i)) 1248 32 rows16927Part11_1248 (by decide +kernel)

#print axioms rows16927Part11


end OMA.SemiMagicCubes.Scale133Local.High
