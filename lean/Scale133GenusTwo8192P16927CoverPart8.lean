import Scale133GenusTwo8192P16927Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cover16927Part8_32 : every (fun i => D16927.tileCover (12288+i)) 32=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 0 32 (by rfl) (by decide +kernel)

private theorem cover16927Part8_64 : every (fun i => D16927.tileCover (12288+i)) 64=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 32 32 cover16927Part8_32 (by decide +kernel)

private theorem cover16927Part8_96 : every (fun i => D16927.tileCover (12288+i)) 96=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 64 32 cover16927Part8_64 (by decide +kernel)

private theorem cover16927Part8_128 : every (fun i => D16927.tileCover (12288+i)) 128=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 96 32 cover16927Part8_96 (by decide +kernel)

private theorem cover16927Part8_160 : every (fun i => D16927.tileCover (12288+i)) 160=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 128 32 cover16927Part8_128 (by decide +kernel)

private theorem cover16927Part8_192 : every (fun i => D16927.tileCover (12288+i)) 192=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 160 32 cover16927Part8_160 (by decide +kernel)

private theorem cover16927Part8_224 : every (fun i => D16927.tileCover (12288+i)) 224=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 192 32 cover16927Part8_192 (by decide +kernel)

private theorem cover16927Part8_256 : every (fun i => D16927.tileCover (12288+i)) 256=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 224 32 cover16927Part8_224 (by decide +kernel)

private theorem cover16927Part8_288 : every (fun i => D16927.tileCover (12288+i)) 288=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 256 32 cover16927Part8_256 (by decide +kernel)

private theorem cover16927Part8_320 : every (fun i => D16927.tileCover (12288+i)) 320=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 288 32 cover16927Part8_288 (by decide +kernel)

private theorem cover16927Part8_352 : every (fun i => D16927.tileCover (12288+i)) 352=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 320 32 cover16927Part8_320 (by decide +kernel)

private theorem cover16927Part8_384 : every (fun i => D16927.tileCover (12288+i)) 384=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 352 32 cover16927Part8_352 (by decide +kernel)

private theorem cover16927Part8_416 : every (fun i => D16927.tileCover (12288+i)) 416=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 384 32 cover16927Part8_384 (by decide +kernel)

private theorem cover16927Part8_448 : every (fun i => D16927.tileCover (12288+i)) 448=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 416 32 cover16927Part8_416 (by decide +kernel)

private theorem cover16927Part8_480 : every (fun i => D16927.tileCover (12288+i)) 480=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 448 32 cover16927Part8_448 (by decide +kernel)

private theorem cover16927Part8_512 : every (fun i => D16927.tileCover (12288+i)) 512=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 480 32 cover16927Part8_480 (by decide +kernel)

private theorem cover16927Part8_544 : every (fun i => D16927.tileCover (12288+i)) 544=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 512 32 cover16927Part8_512 (by decide +kernel)

private theorem cover16927Part8_576 : every (fun i => D16927.tileCover (12288+i)) 576=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 544 32 cover16927Part8_544 (by decide +kernel)

private theorem cover16927Part8_608 : every (fun i => D16927.tileCover (12288+i)) 608=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 576 32 cover16927Part8_576 (by decide +kernel)

private theorem cover16927Part8_640 : every (fun i => D16927.tileCover (12288+i)) 640=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 608 32 cover16927Part8_608 (by decide +kernel)

private theorem cover16927Part8_672 : every (fun i => D16927.tileCover (12288+i)) 672=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 640 32 cover16927Part8_640 (by decide +kernel)

private theorem cover16927Part8_704 : every (fun i => D16927.tileCover (12288+i)) 704=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 672 32 cover16927Part8_672 (by decide +kernel)

private theorem cover16927Part8_736 : every (fun i => D16927.tileCover (12288+i)) 736=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 704 32 cover16927Part8_704 (by decide +kernel)

private theorem cover16927Part8_768 : every (fun i => D16927.tileCover (12288+i)) 768=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 736 32 cover16927Part8_736 (by decide +kernel)

private theorem cover16927Part8_800 : every (fun i => D16927.tileCover (12288+i)) 800=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 768 32 cover16927Part8_768 (by decide +kernel)

private theorem cover16927Part8_832 : every (fun i => D16927.tileCover (12288+i)) 832=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 800 32 cover16927Part8_800 (by decide +kernel)

private theorem cover16927Part8_864 : every (fun i => D16927.tileCover (12288+i)) 864=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 832 32 cover16927Part8_832 (by decide +kernel)

private theorem cover16927Part8_896 : every (fun i => D16927.tileCover (12288+i)) 896=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 864 32 cover16927Part8_864 (by decide +kernel)

private theorem cover16927Part8_928 : every (fun i => D16927.tileCover (12288+i)) 928=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 896 32 cover16927Part8_896 (by decide +kernel)

private theorem cover16927Part8_960 : every (fun i => D16927.tileCover (12288+i)) 960=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 928 32 cover16927Part8_928 (by decide +kernel)

private theorem cover16927Part8_992 : every (fun i => D16927.tileCover (12288+i)) 992=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 960 32 cover16927Part8_960 (by decide +kernel)

private theorem cover16927Part8_1024 : every (fun i => D16927.tileCover (12288+i)) 1024=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 992 32 cover16927Part8_992 (by decide +kernel)

private theorem cover16927Part8_1056 : every (fun i => D16927.tileCover (12288+i)) 1056=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1024 32 cover16927Part8_1024 (by decide +kernel)

private theorem cover16927Part8_1088 : every (fun i => D16927.tileCover (12288+i)) 1088=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1056 32 cover16927Part8_1056 (by decide +kernel)

private theorem cover16927Part8_1120 : every (fun i => D16927.tileCover (12288+i)) 1120=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1088 32 cover16927Part8_1088 (by decide +kernel)

private theorem cover16927Part8_1152 : every (fun i => D16927.tileCover (12288+i)) 1152=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1120 32 cover16927Part8_1120 (by decide +kernel)

private theorem cover16927Part8_1184 : every (fun i => D16927.tileCover (12288+i)) 1184=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1152 32 cover16927Part8_1152 (by decide +kernel)

private theorem cover16927Part8_1216 : every (fun i => D16927.tileCover (12288+i)) 1216=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1184 32 cover16927Part8_1184 (by decide +kernel)

private theorem cover16927Part8_1248 : every (fun i => D16927.tileCover (12288+i)) 1248=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1216 32 cover16927Part8_1216 (by decide +kernel)

private theorem cover16927Part8_1280 : every (fun i => D16927.tileCover (12288+i)) 1280=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1248 32 cover16927Part8_1248 (by decide +kernel)

private theorem cover16927Part8_1312 : every (fun i => D16927.tileCover (12288+i)) 1312=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1280 32 cover16927Part8_1280 (by decide +kernel)

private theorem cover16927Part8_1344 : every (fun i => D16927.tileCover (12288+i)) 1344=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1312 32 cover16927Part8_1312 (by decide +kernel)

private theorem cover16927Part8_1376 : every (fun i => D16927.tileCover (12288+i)) 1376=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1344 32 cover16927Part8_1344 (by decide +kernel)

private theorem cover16927Part8_1408 : every (fun i => D16927.tileCover (12288+i)) 1408=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1376 32 cover16927Part8_1376 (by decide +kernel)

private theorem cover16927Part8_1440 : every (fun i => D16927.tileCover (12288+i)) 1440=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1408 32 cover16927Part8_1408 (by decide +kernel)

private theorem cover16927Part8_1472 : every (fun i => D16927.tileCover (12288+i)) 1472=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1440 32 cover16927Part8_1440 (by decide +kernel)

private theorem cover16927Part8_1504 : every (fun i => D16927.tileCover (12288+i)) 1504=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1472 32 cover16927Part8_1472 (by decide +kernel)

theorem cover16927Part8 : every (fun i => D16927.tileCover (12288+i)) 1536=true :=
  block_extend (fun i => D16927.tileCover (12288+i)) 1504 32 cover16927Part8_1504 (by decide +kernel)

#print axioms cover16927Part8


end OMA.SemiMagicCubes.Scale133Local.High
