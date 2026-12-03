import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cover16927Part9_32 : every (fun i => D16927.tileCover (13824+i)) 32=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 0 32 (by rfl) (by decide +kernel)

private theorem cover16927Part9_64 : every (fun i => D16927.tileCover (13824+i)) 64=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 32 32 cover16927Part9_32 (by decide +kernel)

private theorem cover16927Part9_96 : every (fun i => D16927.tileCover (13824+i)) 96=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 64 32 cover16927Part9_64 (by decide +kernel)

private theorem cover16927Part9_128 : every (fun i => D16927.tileCover (13824+i)) 128=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 96 32 cover16927Part9_96 (by decide +kernel)

private theorem cover16927Part9_160 : every (fun i => D16927.tileCover (13824+i)) 160=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 128 32 cover16927Part9_128 (by decide +kernel)

private theorem cover16927Part9_192 : every (fun i => D16927.tileCover (13824+i)) 192=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 160 32 cover16927Part9_160 (by decide +kernel)

private theorem cover16927Part9_224 : every (fun i => D16927.tileCover (13824+i)) 224=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 192 32 cover16927Part9_192 (by decide +kernel)

private theorem cover16927Part9_256 : every (fun i => D16927.tileCover (13824+i)) 256=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 224 32 cover16927Part9_224 (by decide +kernel)

private theorem cover16927Part9_288 : every (fun i => D16927.tileCover (13824+i)) 288=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 256 32 cover16927Part9_256 (by decide +kernel)

private theorem cover16927Part9_320 : every (fun i => D16927.tileCover (13824+i)) 320=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 288 32 cover16927Part9_288 (by decide +kernel)

private theorem cover16927Part9_352 : every (fun i => D16927.tileCover (13824+i)) 352=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 320 32 cover16927Part9_320 (by decide +kernel)

private theorem cover16927Part9_384 : every (fun i => D16927.tileCover (13824+i)) 384=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 352 32 cover16927Part9_352 (by decide +kernel)

private theorem cover16927Part9_416 : every (fun i => D16927.tileCover (13824+i)) 416=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 384 32 cover16927Part9_384 (by decide +kernel)

private theorem cover16927Part9_448 : every (fun i => D16927.tileCover (13824+i)) 448=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 416 32 cover16927Part9_416 (by decide +kernel)

private theorem cover16927Part9_480 : every (fun i => D16927.tileCover (13824+i)) 480=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 448 32 cover16927Part9_448 (by decide +kernel)

private theorem cover16927Part9_512 : every (fun i => D16927.tileCover (13824+i)) 512=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 480 32 cover16927Part9_480 (by decide +kernel)

private theorem cover16927Part9_544 : every (fun i => D16927.tileCover (13824+i)) 544=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 512 32 cover16927Part9_512 (by decide +kernel)

private theorem cover16927Part9_576 : every (fun i => D16927.tileCover (13824+i)) 576=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 544 32 cover16927Part9_544 (by decide +kernel)

private theorem cover16927Part9_608 : every (fun i => D16927.tileCover (13824+i)) 608=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 576 32 cover16927Part9_576 (by decide +kernel)

private theorem cover16927Part9_640 : every (fun i => D16927.tileCover (13824+i)) 640=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 608 32 cover16927Part9_608 (by decide +kernel)

private theorem cover16927Part9_672 : every (fun i => D16927.tileCover (13824+i)) 672=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 640 32 cover16927Part9_640 (by decide +kernel)

private theorem cover16927Part9_704 : every (fun i => D16927.tileCover (13824+i)) 704=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 672 32 cover16927Part9_672 (by decide +kernel)

private theorem cover16927Part9_736 : every (fun i => D16927.tileCover (13824+i)) 736=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 704 32 cover16927Part9_704 (by decide +kernel)

private theorem cover16927Part9_768 : every (fun i => D16927.tileCover (13824+i)) 768=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 736 32 cover16927Part9_736 (by decide +kernel)

private theorem cover16927Part9_800 : every (fun i => D16927.tileCover (13824+i)) 800=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 768 32 cover16927Part9_768 (by decide +kernel)

private theorem cover16927Part9_832 : every (fun i => D16927.tileCover (13824+i)) 832=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 800 32 cover16927Part9_800 (by decide +kernel)

private theorem cover16927Part9_864 : every (fun i => D16927.tileCover (13824+i)) 864=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 832 32 cover16927Part9_832 (by decide +kernel)

private theorem cover16927Part9_896 : every (fun i => D16927.tileCover (13824+i)) 896=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 864 32 cover16927Part9_864 (by decide +kernel)

private theorem cover16927Part9_928 : every (fun i => D16927.tileCover (13824+i)) 928=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 896 32 cover16927Part9_896 (by decide +kernel)

private theorem cover16927Part9_960 : every (fun i => D16927.tileCover (13824+i)) 960=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 928 32 cover16927Part9_928 (by decide +kernel)

private theorem cover16927Part9_992 : every (fun i => D16927.tileCover (13824+i)) 992=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 960 32 cover16927Part9_960 (by decide +kernel)

private theorem cover16927Part9_1024 : every (fun i => D16927.tileCover (13824+i)) 1024=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 992 32 cover16927Part9_992 (by decide +kernel)

private theorem cover16927Part9_1056 : every (fun i => D16927.tileCover (13824+i)) 1056=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1024 32 cover16927Part9_1024 (by decide +kernel)

private theorem cover16927Part9_1088 : every (fun i => D16927.tileCover (13824+i)) 1088=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1056 32 cover16927Part9_1056 (by decide +kernel)

private theorem cover16927Part9_1120 : every (fun i => D16927.tileCover (13824+i)) 1120=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1088 32 cover16927Part9_1088 (by decide +kernel)

private theorem cover16927Part9_1152 : every (fun i => D16927.tileCover (13824+i)) 1152=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1120 32 cover16927Part9_1120 (by decide +kernel)

private theorem cover16927Part9_1184 : every (fun i => D16927.tileCover (13824+i)) 1184=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1152 32 cover16927Part9_1152 (by decide +kernel)

private theorem cover16927Part9_1216 : every (fun i => D16927.tileCover (13824+i)) 1216=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1184 32 cover16927Part9_1184 (by decide +kernel)

private theorem cover16927Part9_1248 : every (fun i => D16927.tileCover (13824+i)) 1248=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1216 32 cover16927Part9_1216 (by decide +kernel)

private theorem cover16927Part9_1280 : every (fun i => D16927.tileCover (13824+i)) 1280=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1248 32 cover16927Part9_1248 (by decide +kernel)

private theorem cover16927Part9_1312 : every (fun i => D16927.tileCover (13824+i)) 1312=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1280 32 cover16927Part9_1280 (by decide +kernel)

private theorem cover16927Part9_1344 : every (fun i => D16927.tileCover (13824+i)) 1344=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1312 32 cover16927Part9_1312 (by decide +kernel)

private theorem cover16927Part9_1376 : every (fun i => D16927.tileCover (13824+i)) 1376=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1344 32 cover16927Part9_1344 (by decide +kernel)

private theorem cover16927Part9_1408 : every (fun i => D16927.tileCover (13824+i)) 1408=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1376 32 cover16927Part9_1376 (by decide +kernel)

private theorem cover16927Part9_1440 : every (fun i => D16927.tileCover (13824+i)) 1440=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1408 32 cover16927Part9_1408 (by decide +kernel)

private theorem cover16927Part9_1472 : every (fun i => D16927.tileCover (13824+i)) 1472=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1440 32 cover16927Part9_1440 (by decide +kernel)

private theorem cover16927Part9_1504 : every (fun i => D16927.tileCover (13824+i)) 1504=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1472 32 cover16927Part9_1472 (by decide +kernel)

theorem cover16927Part9 : every (fun i => D16927.tileCover (13824+i)) 1536=true :=
  block_extend (fun i => D16927.tileCover (13824+i)) 1504 32 cover16927Part9_1504 (by decide +kernel)

#print axioms cover16927Part9


end OMA.SemiMagicCubes.Scale133Local.High
