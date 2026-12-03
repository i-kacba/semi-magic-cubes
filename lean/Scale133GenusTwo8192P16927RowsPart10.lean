import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows16927Part10_32 : every (fun i => D16927.rowTest (12800+i)) 32=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 0 32 (by rfl) (by decide +kernel)

private theorem rows16927Part10_64 : every (fun i => D16927.rowTest (12800+i)) 64=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 32 32 rows16927Part10_32 (by decide +kernel)

private theorem rows16927Part10_96 : every (fun i => D16927.rowTest (12800+i)) 96=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 64 32 rows16927Part10_64 (by decide +kernel)

private theorem rows16927Part10_128 : every (fun i => D16927.rowTest (12800+i)) 128=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 96 32 rows16927Part10_96 (by decide +kernel)

private theorem rows16927Part10_160 : every (fun i => D16927.rowTest (12800+i)) 160=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 128 32 rows16927Part10_128 (by decide +kernel)

private theorem rows16927Part10_192 : every (fun i => D16927.rowTest (12800+i)) 192=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 160 32 rows16927Part10_160 (by decide +kernel)

private theorem rows16927Part10_224 : every (fun i => D16927.rowTest (12800+i)) 224=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 192 32 rows16927Part10_192 (by decide +kernel)

private theorem rows16927Part10_256 : every (fun i => D16927.rowTest (12800+i)) 256=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 224 32 rows16927Part10_224 (by decide +kernel)

private theorem rows16927Part10_288 : every (fun i => D16927.rowTest (12800+i)) 288=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 256 32 rows16927Part10_256 (by decide +kernel)

private theorem rows16927Part10_320 : every (fun i => D16927.rowTest (12800+i)) 320=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 288 32 rows16927Part10_288 (by decide +kernel)

private theorem rows16927Part10_352 : every (fun i => D16927.rowTest (12800+i)) 352=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 320 32 rows16927Part10_320 (by decide +kernel)

private theorem rows16927Part10_384 : every (fun i => D16927.rowTest (12800+i)) 384=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 352 32 rows16927Part10_352 (by decide +kernel)

private theorem rows16927Part10_416 : every (fun i => D16927.rowTest (12800+i)) 416=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 384 32 rows16927Part10_384 (by decide +kernel)

private theorem rows16927Part10_448 : every (fun i => D16927.rowTest (12800+i)) 448=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 416 32 rows16927Part10_416 (by decide +kernel)

private theorem rows16927Part10_480 : every (fun i => D16927.rowTest (12800+i)) 480=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 448 32 rows16927Part10_448 (by decide +kernel)

private theorem rows16927Part10_512 : every (fun i => D16927.rowTest (12800+i)) 512=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 480 32 rows16927Part10_480 (by decide +kernel)

private theorem rows16927Part10_544 : every (fun i => D16927.rowTest (12800+i)) 544=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 512 32 rows16927Part10_512 (by decide +kernel)

private theorem rows16927Part10_576 : every (fun i => D16927.rowTest (12800+i)) 576=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 544 32 rows16927Part10_544 (by decide +kernel)

private theorem rows16927Part10_608 : every (fun i => D16927.rowTest (12800+i)) 608=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 576 32 rows16927Part10_576 (by decide +kernel)

private theorem rows16927Part10_640 : every (fun i => D16927.rowTest (12800+i)) 640=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 608 32 rows16927Part10_608 (by decide +kernel)

private theorem rows16927Part10_672 : every (fun i => D16927.rowTest (12800+i)) 672=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 640 32 rows16927Part10_640 (by decide +kernel)

private theorem rows16927Part10_704 : every (fun i => D16927.rowTest (12800+i)) 704=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 672 32 rows16927Part10_672 (by decide +kernel)

private theorem rows16927Part10_736 : every (fun i => D16927.rowTest (12800+i)) 736=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 704 32 rows16927Part10_704 (by decide +kernel)

private theorem rows16927Part10_768 : every (fun i => D16927.rowTest (12800+i)) 768=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 736 32 rows16927Part10_736 (by decide +kernel)

private theorem rows16927Part10_800 : every (fun i => D16927.rowTest (12800+i)) 800=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 768 32 rows16927Part10_768 (by decide +kernel)

private theorem rows16927Part10_832 : every (fun i => D16927.rowTest (12800+i)) 832=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 800 32 rows16927Part10_800 (by decide +kernel)

private theorem rows16927Part10_864 : every (fun i => D16927.rowTest (12800+i)) 864=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 832 32 rows16927Part10_832 (by decide +kernel)

private theorem rows16927Part10_896 : every (fun i => D16927.rowTest (12800+i)) 896=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 864 32 rows16927Part10_864 (by decide +kernel)

private theorem rows16927Part10_928 : every (fun i => D16927.rowTest (12800+i)) 928=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 896 32 rows16927Part10_896 (by decide +kernel)

private theorem rows16927Part10_960 : every (fun i => D16927.rowTest (12800+i)) 960=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 928 32 rows16927Part10_928 (by decide +kernel)

private theorem rows16927Part10_992 : every (fun i => D16927.rowTest (12800+i)) 992=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 960 32 rows16927Part10_960 (by decide +kernel)

private theorem rows16927Part10_1024 : every (fun i => D16927.rowTest (12800+i)) 1024=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 992 32 rows16927Part10_992 (by decide +kernel)

private theorem rows16927Part10_1056 : every (fun i => D16927.rowTest (12800+i)) 1056=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1024 32 rows16927Part10_1024 (by decide +kernel)

private theorem rows16927Part10_1088 : every (fun i => D16927.rowTest (12800+i)) 1088=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1056 32 rows16927Part10_1056 (by decide +kernel)

private theorem rows16927Part10_1120 : every (fun i => D16927.rowTest (12800+i)) 1120=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1088 32 rows16927Part10_1088 (by decide +kernel)

private theorem rows16927Part10_1152 : every (fun i => D16927.rowTest (12800+i)) 1152=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1120 32 rows16927Part10_1120 (by decide +kernel)

private theorem rows16927Part10_1184 : every (fun i => D16927.rowTest (12800+i)) 1184=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1152 32 rows16927Part10_1152 (by decide +kernel)

private theorem rows16927Part10_1216 : every (fun i => D16927.rowTest (12800+i)) 1216=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1184 32 rows16927Part10_1184 (by decide +kernel)

private theorem rows16927Part10_1248 : every (fun i => D16927.rowTest (12800+i)) 1248=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1216 32 rows16927Part10_1216 (by decide +kernel)

theorem rows16927Part10 : every (fun i => D16927.rowTest (12800+i)) 1280=true :=
  block_extend (fun i => D16927.rowTest (12800+i)) 1248 32 rows16927Part10_1248 (by decide +kernel)

#print axioms rows16927Part10


end OMA.SemiMagicCubes.Scale133Local.High
