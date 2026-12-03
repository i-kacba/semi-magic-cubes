import Scale133GenusTwo8192P1999Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows1999_32 : every (D1999.rowTest) 32=true :=
  block_extend (D1999.rowTest) 0 32 (by rfl) (by decide +kernel)

private theorem rows1999_64 : every (D1999.rowTest) 64=true :=
  block_extend (D1999.rowTest) 32 32 rows1999_32 (by decide +kernel)

private theorem rows1999_96 : every (D1999.rowTest) 96=true :=
  block_extend (D1999.rowTest) 64 32 rows1999_64 (by decide +kernel)

private theorem rows1999_128 : every (D1999.rowTest) 128=true :=
  block_extend (D1999.rowTest) 96 32 rows1999_96 (by decide +kernel)

private theorem rows1999_160 : every (D1999.rowTest) 160=true :=
  block_extend (D1999.rowTest) 128 32 rows1999_128 (by decide +kernel)

private theorem rows1999_192 : every (D1999.rowTest) 192=true :=
  block_extend (D1999.rowTest) 160 32 rows1999_160 (by decide +kernel)

private theorem rows1999_224 : every (D1999.rowTest) 224=true :=
  block_extend (D1999.rowTest) 192 32 rows1999_192 (by decide +kernel)

private theorem rows1999_256 : every (D1999.rowTest) 256=true :=
  block_extend (D1999.rowTest) 224 32 rows1999_224 (by decide +kernel)

private theorem rows1999_288 : every (D1999.rowTest) 288=true :=
  block_extend (D1999.rowTest) 256 32 rows1999_256 (by decide +kernel)

private theorem rows1999_320 : every (D1999.rowTest) 320=true :=
  block_extend (D1999.rowTest) 288 32 rows1999_288 (by decide +kernel)

private theorem rows1999_352 : every (D1999.rowTest) 352=true :=
  block_extend (D1999.rowTest) 320 32 rows1999_320 (by decide +kernel)

private theorem rows1999_384 : every (D1999.rowTest) 384=true :=
  block_extend (D1999.rowTest) 352 32 rows1999_352 (by decide +kernel)

private theorem rows1999_416 : every (D1999.rowTest) 416=true :=
  block_extend (D1999.rowTest) 384 32 rows1999_384 (by decide +kernel)

private theorem rows1999_448 : every (D1999.rowTest) 448=true :=
  block_extend (D1999.rowTest) 416 32 rows1999_416 (by decide +kernel)

private theorem rows1999_480 : every (D1999.rowTest) 480=true :=
  block_extend (D1999.rowTest) 448 32 rows1999_448 (by decide +kernel)

private theorem rows1999_512 : every (D1999.rowTest) 512=true :=
  block_extend (D1999.rowTest) 480 32 rows1999_480 (by decide +kernel)

private theorem rows1999_544 : every (D1999.rowTest) 544=true :=
  block_extend (D1999.rowTest) 512 32 rows1999_512 (by decide +kernel)

private theorem rows1999_576 : every (D1999.rowTest) 576=true :=
  block_extend (D1999.rowTest) 544 32 rows1999_544 (by decide +kernel)

private theorem rows1999_608 : every (D1999.rowTest) 608=true :=
  block_extend (D1999.rowTest) 576 32 rows1999_576 (by decide +kernel)

private theorem rows1999_640 : every (D1999.rowTest) 640=true :=
  block_extend (D1999.rowTest) 608 32 rows1999_608 (by decide +kernel)

private theorem rows1999_672 : every (D1999.rowTest) 672=true :=
  block_extend (D1999.rowTest) 640 32 rows1999_640 (by decide +kernel)

private theorem rows1999_704 : every (D1999.rowTest) 704=true :=
  block_extend (D1999.rowTest) 672 32 rows1999_672 (by decide +kernel)

private theorem rows1999_736 : every (D1999.rowTest) 736=true :=
  block_extend (D1999.rowTest) 704 32 rows1999_704 (by decide +kernel)

private theorem rows1999_768 : every (D1999.rowTest) 768=true :=
  block_extend (D1999.rowTest) 736 32 rows1999_736 (by decide +kernel)

private theorem rows1999_800 : every (D1999.rowTest) 800=true :=
  block_extend (D1999.rowTest) 768 32 rows1999_768 (by decide +kernel)

private theorem rows1999_832 : every (D1999.rowTest) 832=true :=
  block_extend (D1999.rowTest) 800 32 rows1999_800 (by decide +kernel)

private theorem rows1999_864 : every (D1999.rowTest) 864=true :=
  block_extend (D1999.rowTest) 832 32 rows1999_832 (by decide +kernel)

private theorem rows1999_896 : every (D1999.rowTest) 896=true :=
  block_extend (D1999.rowTest) 864 32 rows1999_864 (by decide +kernel)

private theorem rows1999_928 : every (D1999.rowTest) 928=true :=
  block_extend (D1999.rowTest) 896 32 rows1999_896 (by decide +kernel)

private theorem rows1999_960 : every (D1999.rowTest) 960=true :=
  block_extend (D1999.rowTest) 928 32 rows1999_928 (by decide +kernel)

private theorem rows1999_992 : every (D1999.rowTest) 992=true :=
  block_extend (D1999.rowTest) 960 32 rows1999_960 (by decide +kernel)

private theorem rows1999_1024 : every (D1999.rowTest) 1024=true :=
  block_extend (D1999.rowTest) 992 32 rows1999_992 (by decide +kernel)

private theorem rows1999_1056 : every (D1999.rowTest) 1056=true :=
  block_extend (D1999.rowTest) 1024 32 rows1999_1024 (by decide +kernel)

private theorem rows1999_1088 : every (D1999.rowTest) 1088=true :=
  block_extend (D1999.rowTest) 1056 32 rows1999_1056 (by decide +kernel)

private theorem rows1999_1120 : every (D1999.rowTest) 1120=true :=
  block_extend (D1999.rowTest) 1088 32 rows1999_1088 (by decide +kernel)

private theorem rows1999_1152 : every (D1999.rowTest) 1152=true :=
  block_extend (D1999.rowTest) 1120 32 rows1999_1120 (by decide +kernel)

private theorem rows1999_1184 : every (D1999.rowTest) 1184=true :=
  block_extend (D1999.rowTest) 1152 32 rows1999_1152 (by decide +kernel)

private theorem rows1999_1216 : every (D1999.rowTest) 1216=true :=
  block_extend (D1999.rowTest) 1184 32 rows1999_1184 (by decide +kernel)

private theorem rows1999_1248 : every (D1999.rowTest) 1248=true :=
  block_extend (D1999.rowTest) 1216 32 rows1999_1216 (by decide +kernel)

private theorem rows1999_1280 : every (D1999.rowTest) 1280=true :=
  block_extend (D1999.rowTest) 1248 32 rows1999_1248 (by decide +kernel)

private theorem rows1999_1312 : every (D1999.rowTest) 1312=true :=
  block_extend (D1999.rowTest) 1280 32 rows1999_1280 (by decide +kernel)

private theorem rows1999_1344 : every (D1999.rowTest) 1344=true :=
  block_extend (D1999.rowTest) 1312 32 rows1999_1312 (by decide +kernel)

private theorem rows1999_1376 : every (D1999.rowTest) 1376=true :=
  block_extend (D1999.rowTest) 1344 32 rows1999_1344 (by decide +kernel)

private theorem rows1999_1408 : every (D1999.rowTest) 1408=true :=
  block_extend (D1999.rowTest) 1376 32 rows1999_1376 (by decide +kernel)

private theorem rows1999_1440 : every (D1999.rowTest) 1440=true :=
  block_extend (D1999.rowTest) 1408 32 rows1999_1408 (by decide +kernel)

private theorem rows1999_1472 : every (D1999.rowTest) 1472=true :=
  block_extend (D1999.rowTest) 1440 32 rows1999_1440 (by decide +kernel)

private theorem rows1999_1504 : every (D1999.rowTest) 1504=true :=
  block_extend (D1999.rowTest) 1472 32 rows1999_1472 (by decide +kernel)

private theorem rows1999_1536 : every (D1999.rowTest) 1536=true :=
  block_extend (D1999.rowTest) 1504 32 rows1999_1504 (by decide +kernel)

private theorem rows1999_1568 : every (D1999.rowTest) 1568=true :=
  block_extend (D1999.rowTest) 1536 32 rows1999_1536 (by decide +kernel)

private theorem rows1999_1600 : every (D1999.rowTest) 1600=true :=
  block_extend (D1999.rowTest) 1568 32 rows1999_1568 (by decide +kernel)

private theorem rows1999_1632 : every (D1999.rowTest) 1632=true :=
  block_extend (D1999.rowTest) 1600 32 rows1999_1600 (by decide +kernel)

private theorem rows1999_1664 : every (D1999.rowTest) 1664=true :=
  block_extend (D1999.rowTest) 1632 32 rows1999_1632 (by decide +kernel)

private theorem rows1999_1696 : every (D1999.rowTest) 1696=true :=
  block_extend (D1999.rowTest) 1664 32 rows1999_1664 (by decide +kernel)

private theorem rows1999_1728 : every (D1999.rowTest) 1728=true :=
  block_extend (D1999.rowTest) 1696 32 rows1999_1696 (by decide +kernel)

private theorem rows1999_1760 : every (D1999.rowTest) 1760=true :=
  block_extend (D1999.rowTest) 1728 32 rows1999_1728 (by decide +kernel)

private theorem rows1999_1792 : every (D1999.rowTest) 1792=true :=
  block_extend (D1999.rowTest) 1760 32 rows1999_1760 (by decide +kernel)

private theorem rows1999_1824 : every (D1999.rowTest) 1824=true :=
  block_extend (D1999.rowTest) 1792 32 rows1999_1792 (by decide +kernel)

private theorem rows1999_1856 : every (D1999.rowTest) 1856=true :=
  block_extend (D1999.rowTest) 1824 32 rows1999_1824 (by decide +kernel)

private theorem rows1999_1888 : every (D1999.rowTest) 1888=true :=
  block_extend (D1999.rowTest) 1856 32 rows1999_1856 (by decide +kernel)

private theorem rows1999_1920 : every (D1999.rowTest) 1920=true :=
  block_extend (D1999.rowTest) 1888 32 rows1999_1888 (by decide +kernel)

private theorem rows1999_1952 : every (D1999.rowTest) 1952=true :=
  block_extend (D1999.rowTest) 1920 32 rows1999_1920 (by decide +kernel)

private theorem rows1999_1984 : every (D1999.rowTest) 1984=true :=
  block_extend (D1999.rowTest) 1952 32 rows1999_1952 (by decide +kernel)

theorem rows1999 : every (D1999.rowTest) 1999=true :=
  block_extend (D1999.rowTest) 1984 15 rows1999_1984 (by decide +kernel)

#print axioms rows1999


end OMA.SemiMagicCubes.Scale133Local.High
