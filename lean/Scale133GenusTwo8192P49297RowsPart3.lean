import Scale133GenusTwo8192P49297Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows49297Part3_32 : every (fun i => D49297.rowTest (18432+i)) 32=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 0 32 (by rfl) (by decide +kernel)

private theorem rows49297Part3_64 : every (fun i => D49297.rowTest (18432+i)) 64=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 32 32 rows49297Part3_32 (by decide +kernel)

private theorem rows49297Part3_96 : every (fun i => D49297.rowTest (18432+i)) 96=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 64 32 rows49297Part3_64 (by decide +kernel)

private theorem rows49297Part3_128 : every (fun i => D49297.rowTest (18432+i)) 128=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 96 32 rows49297Part3_96 (by decide +kernel)

private theorem rows49297Part3_160 : every (fun i => D49297.rowTest (18432+i)) 160=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 128 32 rows49297Part3_128 (by decide +kernel)

private theorem rows49297Part3_192 : every (fun i => D49297.rowTest (18432+i)) 192=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 160 32 rows49297Part3_160 (by decide +kernel)

private theorem rows49297Part3_224 : every (fun i => D49297.rowTest (18432+i)) 224=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 192 32 rows49297Part3_192 (by decide +kernel)

private theorem rows49297Part3_256 : every (fun i => D49297.rowTest (18432+i)) 256=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 224 32 rows49297Part3_224 (by decide +kernel)

private theorem rows49297Part3_288 : every (fun i => D49297.rowTest (18432+i)) 288=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 256 32 rows49297Part3_256 (by decide +kernel)

private theorem rows49297Part3_320 : every (fun i => D49297.rowTest (18432+i)) 320=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 288 32 rows49297Part3_288 (by decide +kernel)

private theorem rows49297Part3_352 : every (fun i => D49297.rowTest (18432+i)) 352=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 320 32 rows49297Part3_320 (by decide +kernel)

private theorem rows49297Part3_384 : every (fun i => D49297.rowTest (18432+i)) 384=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 352 32 rows49297Part3_352 (by decide +kernel)

private theorem rows49297Part3_416 : every (fun i => D49297.rowTest (18432+i)) 416=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 384 32 rows49297Part3_384 (by decide +kernel)

private theorem rows49297Part3_448 : every (fun i => D49297.rowTest (18432+i)) 448=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 416 32 rows49297Part3_416 (by decide +kernel)

private theorem rows49297Part3_480 : every (fun i => D49297.rowTest (18432+i)) 480=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 448 32 rows49297Part3_448 (by decide +kernel)

private theorem rows49297Part3_512 : every (fun i => D49297.rowTest (18432+i)) 512=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 480 32 rows49297Part3_480 (by decide +kernel)

private theorem rows49297Part3_544 : every (fun i => D49297.rowTest (18432+i)) 544=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 512 32 rows49297Part3_512 (by decide +kernel)

private theorem rows49297Part3_576 : every (fun i => D49297.rowTest (18432+i)) 576=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 544 32 rows49297Part3_544 (by decide +kernel)

private theorem rows49297Part3_608 : every (fun i => D49297.rowTest (18432+i)) 608=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 576 32 rows49297Part3_576 (by decide +kernel)

private theorem rows49297Part3_640 : every (fun i => D49297.rowTest (18432+i)) 640=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 608 32 rows49297Part3_608 (by decide +kernel)

private theorem rows49297Part3_672 : every (fun i => D49297.rowTest (18432+i)) 672=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 640 32 rows49297Part3_640 (by decide +kernel)

private theorem rows49297Part3_704 : every (fun i => D49297.rowTest (18432+i)) 704=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 672 32 rows49297Part3_672 (by decide +kernel)

private theorem rows49297Part3_736 : every (fun i => D49297.rowTest (18432+i)) 736=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 704 32 rows49297Part3_704 (by decide +kernel)

private theorem rows49297Part3_768 : every (fun i => D49297.rowTest (18432+i)) 768=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 736 32 rows49297Part3_736 (by decide +kernel)

private theorem rows49297Part3_800 : every (fun i => D49297.rowTest (18432+i)) 800=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 768 32 rows49297Part3_768 (by decide +kernel)

private theorem rows49297Part3_832 : every (fun i => D49297.rowTest (18432+i)) 832=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 800 32 rows49297Part3_800 (by decide +kernel)

private theorem rows49297Part3_864 : every (fun i => D49297.rowTest (18432+i)) 864=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 832 32 rows49297Part3_832 (by decide +kernel)

private theorem rows49297Part3_896 : every (fun i => D49297.rowTest (18432+i)) 896=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 864 32 rows49297Part3_864 (by decide +kernel)

private theorem rows49297Part3_928 : every (fun i => D49297.rowTest (18432+i)) 928=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 896 32 rows49297Part3_896 (by decide +kernel)

private theorem rows49297Part3_960 : every (fun i => D49297.rowTest (18432+i)) 960=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 928 32 rows49297Part3_928 (by decide +kernel)

private theorem rows49297Part3_992 : every (fun i => D49297.rowTest (18432+i)) 992=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 960 32 rows49297Part3_960 (by decide +kernel)

private theorem rows49297Part3_1024 : every (fun i => D49297.rowTest (18432+i)) 1024=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 992 32 rows49297Part3_992 (by decide +kernel)

private theorem rows49297Part3_1056 : every (fun i => D49297.rowTest (18432+i)) 1056=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1024 32 rows49297Part3_1024 (by decide +kernel)

private theorem rows49297Part3_1088 : every (fun i => D49297.rowTest (18432+i)) 1088=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1056 32 rows49297Part3_1056 (by decide +kernel)

private theorem rows49297Part3_1120 : every (fun i => D49297.rowTest (18432+i)) 1120=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1088 32 rows49297Part3_1088 (by decide +kernel)

private theorem rows49297Part3_1152 : every (fun i => D49297.rowTest (18432+i)) 1152=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1120 32 rows49297Part3_1120 (by decide +kernel)

private theorem rows49297Part3_1184 : every (fun i => D49297.rowTest (18432+i)) 1184=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1152 32 rows49297Part3_1152 (by decide +kernel)

private theorem rows49297Part3_1216 : every (fun i => D49297.rowTest (18432+i)) 1216=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1184 32 rows49297Part3_1184 (by decide +kernel)

private theorem rows49297Part3_1248 : every (fun i => D49297.rowTest (18432+i)) 1248=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1216 32 rows49297Part3_1216 (by decide +kernel)

private theorem rows49297Part3_1280 : every (fun i => D49297.rowTest (18432+i)) 1280=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1248 32 rows49297Part3_1248 (by decide +kernel)

private theorem rows49297Part3_1312 : every (fun i => D49297.rowTest (18432+i)) 1312=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1280 32 rows49297Part3_1280 (by decide +kernel)

private theorem rows49297Part3_1344 : every (fun i => D49297.rowTest (18432+i)) 1344=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1312 32 rows49297Part3_1312 (by decide +kernel)

private theorem rows49297Part3_1376 : every (fun i => D49297.rowTest (18432+i)) 1376=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1344 32 rows49297Part3_1344 (by decide +kernel)

private theorem rows49297Part3_1408 : every (fun i => D49297.rowTest (18432+i)) 1408=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1376 32 rows49297Part3_1376 (by decide +kernel)

private theorem rows49297Part3_1440 : every (fun i => D49297.rowTest (18432+i)) 1440=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1408 32 rows49297Part3_1408 (by decide +kernel)

private theorem rows49297Part3_1472 : every (fun i => D49297.rowTest (18432+i)) 1472=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1440 32 rows49297Part3_1440 (by decide +kernel)

private theorem rows49297Part3_1504 : every (fun i => D49297.rowTest (18432+i)) 1504=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1472 32 rows49297Part3_1472 (by decide +kernel)

private theorem rows49297Part3_1536 : every (fun i => D49297.rowTest (18432+i)) 1536=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1504 32 rows49297Part3_1504 (by decide +kernel)

private theorem rows49297Part3_1568 : every (fun i => D49297.rowTest (18432+i)) 1568=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1536 32 rows49297Part3_1536 (by decide +kernel)

private theorem rows49297Part3_1600 : every (fun i => D49297.rowTest (18432+i)) 1600=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1568 32 rows49297Part3_1568 (by decide +kernel)

private theorem rows49297Part3_1632 : every (fun i => D49297.rowTest (18432+i)) 1632=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1600 32 rows49297Part3_1600 (by decide +kernel)

private theorem rows49297Part3_1664 : every (fun i => D49297.rowTest (18432+i)) 1664=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1632 32 rows49297Part3_1632 (by decide +kernel)

private theorem rows49297Part3_1696 : every (fun i => D49297.rowTest (18432+i)) 1696=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1664 32 rows49297Part3_1664 (by decide +kernel)

private theorem rows49297Part3_1728 : every (fun i => D49297.rowTest (18432+i)) 1728=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1696 32 rows49297Part3_1696 (by decide +kernel)

private theorem rows49297Part3_1760 : every (fun i => D49297.rowTest (18432+i)) 1760=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1728 32 rows49297Part3_1728 (by decide +kernel)

private theorem rows49297Part3_1792 : every (fun i => D49297.rowTest (18432+i)) 1792=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1760 32 rows49297Part3_1760 (by decide +kernel)

private theorem rows49297Part3_1824 : every (fun i => D49297.rowTest (18432+i)) 1824=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1792 32 rows49297Part3_1792 (by decide +kernel)

private theorem rows49297Part3_1856 : every (fun i => D49297.rowTest (18432+i)) 1856=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1824 32 rows49297Part3_1824 (by decide +kernel)

private theorem rows49297Part3_1888 : every (fun i => D49297.rowTest (18432+i)) 1888=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1856 32 rows49297Part3_1856 (by decide +kernel)

private theorem rows49297Part3_1920 : every (fun i => D49297.rowTest (18432+i)) 1920=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1888 32 rows49297Part3_1888 (by decide +kernel)

private theorem rows49297Part3_1952 : every (fun i => D49297.rowTest (18432+i)) 1952=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1920 32 rows49297Part3_1920 (by decide +kernel)

private theorem rows49297Part3_1984 : every (fun i => D49297.rowTest (18432+i)) 1984=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1952 32 rows49297Part3_1952 (by decide +kernel)

private theorem rows49297Part3_2016 : every (fun i => D49297.rowTest (18432+i)) 2016=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 1984 32 rows49297Part3_1984 (by decide +kernel)

private theorem rows49297Part3_2048 : every (fun i => D49297.rowTest (18432+i)) 2048=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2016 32 rows49297Part3_2016 (by decide +kernel)

private theorem rows49297Part3_2080 : every (fun i => D49297.rowTest (18432+i)) 2080=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2048 32 rows49297Part3_2048 (by decide +kernel)

private theorem rows49297Part3_2112 : every (fun i => D49297.rowTest (18432+i)) 2112=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2080 32 rows49297Part3_2080 (by decide +kernel)

private theorem rows49297Part3_2144 : every (fun i => D49297.rowTest (18432+i)) 2144=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2112 32 rows49297Part3_2112 (by decide +kernel)

private theorem rows49297Part3_2176 : every (fun i => D49297.rowTest (18432+i)) 2176=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2144 32 rows49297Part3_2144 (by decide +kernel)

private theorem rows49297Part3_2208 : every (fun i => D49297.rowTest (18432+i)) 2208=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2176 32 rows49297Part3_2176 (by decide +kernel)

private theorem rows49297Part3_2240 : every (fun i => D49297.rowTest (18432+i)) 2240=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2208 32 rows49297Part3_2208 (by decide +kernel)

private theorem rows49297Part3_2272 : every (fun i => D49297.rowTest (18432+i)) 2272=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2240 32 rows49297Part3_2240 (by decide +kernel)

private theorem rows49297Part3_2304 : every (fun i => D49297.rowTest (18432+i)) 2304=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2272 32 rows49297Part3_2272 (by decide +kernel)

private theorem rows49297Part3_2336 : every (fun i => D49297.rowTest (18432+i)) 2336=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2304 32 rows49297Part3_2304 (by decide +kernel)

private theorem rows49297Part3_2368 : every (fun i => D49297.rowTest (18432+i)) 2368=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2336 32 rows49297Part3_2336 (by decide +kernel)

private theorem rows49297Part3_2400 : every (fun i => D49297.rowTest (18432+i)) 2400=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2368 32 rows49297Part3_2368 (by decide +kernel)

private theorem rows49297Part3_2432 : every (fun i => D49297.rowTest (18432+i)) 2432=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2400 32 rows49297Part3_2400 (by decide +kernel)

private theorem rows49297Part3_2464 : every (fun i => D49297.rowTest (18432+i)) 2464=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2432 32 rows49297Part3_2432 (by decide +kernel)

private theorem rows49297Part3_2496 : every (fun i => D49297.rowTest (18432+i)) 2496=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2464 32 rows49297Part3_2464 (by decide +kernel)

private theorem rows49297Part3_2528 : every (fun i => D49297.rowTest (18432+i)) 2528=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2496 32 rows49297Part3_2496 (by decide +kernel)

private theorem rows49297Part3_2560 : every (fun i => D49297.rowTest (18432+i)) 2560=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2528 32 rows49297Part3_2528 (by decide +kernel)

private theorem rows49297Part3_2592 : every (fun i => D49297.rowTest (18432+i)) 2592=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2560 32 rows49297Part3_2560 (by decide +kernel)

private theorem rows49297Part3_2624 : every (fun i => D49297.rowTest (18432+i)) 2624=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2592 32 rows49297Part3_2592 (by decide +kernel)

private theorem rows49297Part3_2656 : every (fun i => D49297.rowTest (18432+i)) 2656=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2624 32 rows49297Part3_2624 (by decide +kernel)

private theorem rows49297Part3_2688 : every (fun i => D49297.rowTest (18432+i)) 2688=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2656 32 rows49297Part3_2656 (by decide +kernel)

private theorem rows49297Part3_2720 : every (fun i => D49297.rowTest (18432+i)) 2720=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2688 32 rows49297Part3_2688 (by decide +kernel)

private theorem rows49297Part3_2752 : every (fun i => D49297.rowTest (18432+i)) 2752=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2720 32 rows49297Part3_2720 (by decide +kernel)

private theorem rows49297Part3_2784 : every (fun i => D49297.rowTest (18432+i)) 2784=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2752 32 rows49297Part3_2752 (by decide +kernel)

private theorem rows49297Part3_2816 : every (fun i => D49297.rowTest (18432+i)) 2816=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2784 32 rows49297Part3_2784 (by decide +kernel)

private theorem rows49297Part3_2848 : every (fun i => D49297.rowTest (18432+i)) 2848=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2816 32 rows49297Part3_2816 (by decide +kernel)

private theorem rows49297Part3_2880 : every (fun i => D49297.rowTest (18432+i)) 2880=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2848 32 rows49297Part3_2848 (by decide +kernel)

private theorem rows49297Part3_2912 : every (fun i => D49297.rowTest (18432+i)) 2912=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2880 32 rows49297Part3_2880 (by decide +kernel)

private theorem rows49297Part3_2944 : every (fun i => D49297.rowTest (18432+i)) 2944=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2912 32 rows49297Part3_2912 (by decide +kernel)

private theorem rows49297Part3_2976 : every (fun i => D49297.rowTest (18432+i)) 2976=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2944 32 rows49297Part3_2944 (by decide +kernel)

private theorem rows49297Part3_3008 : every (fun i => D49297.rowTest (18432+i)) 3008=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 2976 32 rows49297Part3_2976 (by decide +kernel)

private theorem rows49297Part3_3040 : every (fun i => D49297.rowTest (18432+i)) 3040=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3008 32 rows49297Part3_3008 (by decide +kernel)

private theorem rows49297Part3_3072 : every (fun i => D49297.rowTest (18432+i)) 3072=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3040 32 rows49297Part3_3040 (by decide +kernel)

private theorem rows49297Part3_3104 : every (fun i => D49297.rowTest (18432+i)) 3104=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3072 32 rows49297Part3_3072 (by decide +kernel)

private theorem rows49297Part3_3136 : every (fun i => D49297.rowTest (18432+i)) 3136=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3104 32 rows49297Part3_3104 (by decide +kernel)

private theorem rows49297Part3_3168 : every (fun i => D49297.rowTest (18432+i)) 3168=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3136 32 rows49297Part3_3136 (by decide +kernel)

private theorem rows49297Part3_3200 : every (fun i => D49297.rowTest (18432+i)) 3200=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3168 32 rows49297Part3_3168 (by decide +kernel)

private theorem rows49297Part3_3232 : every (fun i => D49297.rowTest (18432+i)) 3232=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3200 32 rows49297Part3_3200 (by decide +kernel)

private theorem rows49297Part3_3264 : every (fun i => D49297.rowTest (18432+i)) 3264=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3232 32 rows49297Part3_3232 (by decide +kernel)

private theorem rows49297Part3_3296 : every (fun i => D49297.rowTest (18432+i)) 3296=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3264 32 rows49297Part3_3264 (by decide +kernel)

private theorem rows49297Part3_3328 : every (fun i => D49297.rowTest (18432+i)) 3328=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3296 32 rows49297Part3_3296 (by decide +kernel)

private theorem rows49297Part3_3360 : every (fun i => D49297.rowTest (18432+i)) 3360=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3328 32 rows49297Part3_3328 (by decide +kernel)

private theorem rows49297Part3_3392 : every (fun i => D49297.rowTest (18432+i)) 3392=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3360 32 rows49297Part3_3360 (by decide +kernel)

private theorem rows49297Part3_3424 : every (fun i => D49297.rowTest (18432+i)) 3424=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3392 32 rows49297Part3_3392 (by decide +kernel)

private theorem rows49297Part3_3456 : every (fun i => D49297.rowTest (18432+i)) 3456=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3424 32 rows49297Part3_3424 (by decide +kernel)

private theorem rows49297Part3_3488 : every (fun i => D49297.rowTest (18432+i)) 3488=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3456 32 rows49297Part3_3456 (by decide +kernel)

private theorem rows49297Part3_3520 : every (fun i => D49297.rowTest (18432+i)) 3520=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3488 32 rows49297Part3_3488 (by decide +kernel)

private theorem rows49297Part3_3552 : every (fun i => D49297.rowTest (18432+i)) 3552=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3520 32 rows49297Part3_3520 (by decide +kernel)

private theorem rows49297Part3_3584 : every (fun i => D49297.rowTest (18432+i)) 3584=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3552 32 rows49297Part3_3552 (by decide +kernel)

private theorem rows49297Part3_3616 : every (fun i => D49297.rowTest (18432+i)) 3616=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3584 32 rows49297Part3_3584 (by decide +kernel)

private theorem rows49297Part3_3648 : every (fun i => D49297.rowTest (18432+i)) 3648=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3616 32 rows49297Part3_3616 (by decide +kernel)

private theorem rows49297Part3_3680 : every (fun i => D49297.rowTest (18432+i)) 3680=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3648 32 rows49297Part3_3648 (by decide +kernel)

private theorem rows49297Part3_3712 : every (fun i => D49297.rowTest (18432+i)) 3712=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3680 32 rows49297Part3_3680 (by decide +kernel)

private theorem rows49297Part3_3744 : every (fun i => D49297.rowTest (18432+i)) 3744=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3712 32 rows49297Part3_3712 (by decide +kernel)

private theorem rows49297Part3_3776 : every (fun i => D49297.rowTest (18432+i)) 3776=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3744 32 rows49297Part3_3744 (by decide +kernel)

private theorem rows49297Part3_3808 : every (fun i => D49297.rowTest (18432+i)) 3808=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3776 32 rows49297Part3_3776 (by decide +kernel)

private theorem rows49297Part3_3840 : every (fun i => D49297.rowTest (18432+i)) 3840=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3808 32 rows49297Part3_3808 (by decide +kernel)

private theorem rows49297Part3_3872 : every (fun i => D49297.rowTest (18432+i)) 3872=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3840 32 rows49297Part3_3840 (by decide +kernel)

private theorem rows49297Part3_3904 : every (fun i => D49297.rowTest (18432+i)) 3904=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3872 32 rows49297Part3_3872 (by decide +kernel)

private theorem rows49297Part3_3936 : every (fun i => D49297.rowTest (18432+i)) 3936=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3904 32 rows49297Part3_3904 (by decide +kernel)

private theorem rows49297Part3_3968 : every (fun i => D49297.rowTest (18432+i)) 3968=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3936 32 rows49297Part3_3936 (by decide +kernel)

private theorem rows49297Part3_4000 : every (fun i => D49297.rowTest (18432+i)) 4000=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 3968 32 rows49297Part3_3968 (by decide +kernel)

private theorem rows49297Part3_4032 : every (fun i => D49297.rowTest (18432+i)) 4032=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4000 32 rows49297Part3_4000 (by decide +kernel)

private theorem rows49297Part3_4064 : every (fun i => D49297.rowTest (18432+i)) 4064=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4032 32 rows49297Part3_4032 (by decide +kernel)

private theorem rows49297Part3_4096 : every (fun i => D49297.rowTest (18432+i)) 4096=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4064 32 rows49297Part3_4064 (by decide +kernel)

private theorem rows49297Part3_4128 : every (fun i => D49297.rowTest (18432+i)) 4128=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4096 32 rows49297Part3_4096 (by decide +kernel)

private theorem rows49297Part3_4160 : every (fun i => D49297.rowTest (18432+i)) 4160=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4128 32 rows49297Part3_4128 (by decide +kernel)

private theorem rows49297Part3_4192 : every (fun i => D49297.rowTest (18432+i)) 4192=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4160 32 rows49297Part3_4160 (by decide +kernel)

private theorem rows49297Part3_4224 : every (fun i => D49297.rowTest (18432+i)) 4224=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4192 32 rows49297Part3_4192 (by decide +kernel)

private theorem rows49297Part3_4256 : every (fun i => D49297.rowTest (18432+i)) 4256=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4224 32 rows49297Part3_4224 (by decide +kernel)

private theorem rows49297Part3_4288 : every (fun i => D49297.rowTest (18432+i)) 4288=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4256 32 rows49297Part3_4256 (by decide +kernel)

private theorem rows49297Part3_4320 : every (fun i => D49297.rowTest (18432+i)) 4320=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4288 32 rows49297Part3_4288 (by decide +kernel)

private theorem rows49297Part3_4352 : every (fun i => D49297.rowTest (18432+i)) 4352=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4320 32 rows49297Part3_4320 (by decide +kernel)

private theorem rows49297Part3_4384 : every (fun i => D49297.rowTest (18432+i)) 4384=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4352 32 rows49297Part3_4352 (by decide +kernel)

private theorem rows49297Part3_4416 : every (fun i => D49297.rowTest (18432+i)) 4416=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4384 32 rows49297Part3_4384 (by decide +kernel)

private theorem rows49297Part3_4448 : every (fun i => D49297.rowTest (18432+i)) 4448=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4416 32 rows49297Part3_4416 (by decide +kernel)

private theorem rows49297Part3_4480 : every (fun i => D49297.rowTest (18432+i)) 4480=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4448 32 rows49297Part3_4448 (by decide +kernel)

private theorem rows49297Part3_4512 : every (fun i => D49297.rowTest (18432+i)) 4512=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4480 32 rows49297Part3_4480 (by decide +kernel)

private theorem rows49297Part3_4544 : every (fun i => D49297.rowTest (18432+i)) 4544=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4512 32 rows49297Part3_4512 (by decide +kernel)

private theorem rows49297Part3_4576 : every (fun i => D49297.rowTest (18432+i)) 4576=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4544 32 rows49297Part3_4544 (by decide +kernel)

private theorem rows49297Part3_4608 : every (fun i => D49297.rowTest (18432+i)) 4608=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4576 32 rows49297Part3_4576 (by decide +kernel)

private theorem rows49297Part3_4640 : every (fun i => D49297.rowTest (18432+i)) 4640=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4608 32 rows49297Part3_4608 (by decide +kernel)

private theorem rows49297Part3_4672 : every (fun i => D49297.rowTest (18432+i)) 4672=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4640 32 rows49297Part3_4640 (by decide +kernel)

private theorem rows49297Part3_4704 : every (fun i => D49297.rowTest (18432+i)) 4704=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4672 32 rows49297Part3_4672 (by decide +kernel)

private theorem rows49297Part3_4736 : every (fun i => D49297.rowTest (18432+i)) 4736=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4704 32 rows49297Part3_4704 (by decide +kernel)

private theorem rows49297Part3_4768 : every (fun i => D49297.rowTest (18432+i)) 4768=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4736 32 rows49297Part3_4736 (by decide +kernel)

private theorem rows49297Part3_4800 : every (fun i => D49297.rowTest (18432+i)) 4800=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4768 32 rows49297Part3_4768 (by decide +kernel)

private theorem rows49297Part3_4832 : every (fun i => D49297.rowTest (18432+i)) 4832=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4800 32 rows49297Part3_4800 (by decide +kernel)

private theorem rows49297Part3_4864 : every (fun i => D49297.rowTest (18432+i)) 4864=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4832 32 rows49297Part3_4832 (by decide +kernel)

private theorem rows49297Part3_4896 : every (fun i => D49297.rowTest (18432+i)) 4896=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4864 32 rows49297Part3_4864 (by decide +kernel)

private theorem rows49297Part3_4928 : every (fun i => D49297.rowTest (18432+i)) 4928=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4896 32 rows49297Part3_4896 (by decide +kernel)

private theorem rows49297Part3_4960 : every (fun i => D49297.rowTest (18432+i)) 4960=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4928 32 rows49297Part3_4928 (by decide +kernel)

private theorem rows49297Part3_4992 : every (fun i => D49297.rowTest (18432+i)) 4992=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4960 32 rows49297Part3_4960 (by decide +kernel)

private theorem rows49297Part3_5024 : every (fun i => D49297.rowTest (18432+i)) 5024=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 4992 32 rows49297Part3_4992 (by decide +kernel)

private theorem rows49297Part3_5056 : every (fun i => D49297.rowTest (18432+i)) 5056=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5024 32 rows49297Part3_5024 (by decide +kernel)

private theorem rows49297Part3_5088 : every (fun i => D49297.rowTest (18432+i)) 5088=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5056 32 rows49297Part3_5056 (by decide +kernel)

private theorem rows49297Part3_5120 : every (fun i => D49297.rowTest (18432+i)) 5120=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5088 32 rows49297Part3_5088 (by decide +kernel)

private theorem rows49297Part3_5152 : every (fun i => D49297.rowTest (18432+i)) 5152=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5120 32 rows49297Part3_5120 (by decide +kernel)

private theorem rows49297Part3_5184 : every (fun i => D49297.rowTest (18432+i)) 5184=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5152 32 rows49297Part3_5152 (by decide +kernel)

private theorem rows49297Part3_5216 : every (fun i => D49297.rowTest (18432+i)) 5216=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5184 32 rows49297Part3_5184 (by decide +kernel)

private theorem rows49297Part3_5248 : every (fun i => D49297.rowTest (18432+i)) 5248=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5216 32 rows49297Part3_5216 (by decide +kernel)

private theorem rows49297Part3_5280 : every (fun i => D49297.rowTest (18432+i)) 5280=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5248 32 rows49297Part3_5248 (by decide +kernel)

private theorem rows49297Part3_5312 : every (fun i => D49297.rowTest (18432+i)) 5312=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5280 32 rows49297Part3_5280 (by decide +kernel)

private theorem rows49297Part3_5344 : every (fun i => D49297.rowTest (18432+i)) 5344=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5312 32 rows49297Part3_5312 (by decide +kernel)

private theorem rows49297Part3_5376 : every (fun i => D49297.rowTest (18432+i)) 5376=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5344 32 rows49297Part3_5344 (by decide +kernel)

private theorem rows49297Part3_5408 : every (fun i => D49297.rowTest (18432+i)) 5408=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5376 32 rows49297Part3_5376 (by decide +kernel)

private theorem rows49297Part3_5440 : every (fun i => D49297.rowTest (18432+i)) 5440=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5408 32 rows49297Part3_5408 (by decide +kernel)

private theorem rows49297Part3_5472 : every (fun i => D49297.rowTest (18432+i)) 5472=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5440 32 rows49297Part3_5440 (by decide +kernel)

private theorem rows49297Part3_5504 : every (fun i => D49297.rowTest (18432+i)) 5504=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5472 32 rows49297Part3_5472 (by decide +kernel)

private theorem rows49297Part3_5536 : every (fun i => D49297.rowTest (18432+i)) 5536=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5504 32 rows49297Part3_5504 (by decide +kernel)

private theorem rows49297Part3_5568 : every (fun i => D49297.rowTest (18432+i)) 5568=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5536 32 rows49297Part3_5536 (by decide +kernel)

private theorem rows49297Part3_5600 : every (fun i => D49297.rowTest (18432+i)) 5600=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5568 32 rows49297Part3_5568 (by decide +kernel)

private theorem rows49297Part3_5632 : every (fun i => D49297.rowTest (18432+i)) 5632=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5600 32 rows49297Part3_5600 (by decide +kernel)

private theorem rows49297Part3_5664 : every (fun i => D49297.rowTest (18432+i)) 5664=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5632 32 rows49297Part3_5632 (by decide +kernel)

private theorem rows49297Part3_5696 : every (fun i => D49297.rowTest (18432+i)) 5696=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5664 32 rows49297Part3_5664 (by decide +kernel)

private theorem rows49297Part3_5728 : every (fun i => D49297.rowTest (18432+i)) 5728=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5696 32 rows49297Part3_5696 (by decide +kernel)

private theorem rows49297Part3_5760 : every (fun i => D49297.rowTest (18432+i)) 5760=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5728 32 rows49297Part3_5728 (by decide +kernel)

private theorem rows49297Part3_5792 : every (fun i => D49297.rowTest (18432+i)) 5792=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5760 32 rows49297Part3_5760 (by decide +kernel)

private theorem rows49297Part3_5824 : every (fun i => D49297.rowTest (18432+i)) 5824=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5792 32 rows49297Part3_5792 (by decide +kernel)

private theorem rows49297Part3_5856 : every (fun i => D49297.rowTest (18432+i)) 5856=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5824 32 rows49297Part3_5824 (by decide +kernel)

private theorem rows49297Part3_5888 : every (fun i => D49297.rowTest (18432+i)) 5888=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5856 32 rows49297Part3_5856 (by decide +kernel)

private theorem rows49297Part3_5920 : every (fun i => D49297.rowTest (18432+i)) 5920=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5888 32 rows49297Part3_5888 (by decide +kernel)

private theorem rows49297Part3_5952 : every (fun i => D49297.rowTest (18432+i)) 5952=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5920 32 rows49297Part3_5920 (by decide +kernel)

private theorem rows49297Part3_5984 : every (fun i => D49297.rowTest (18432+i)) 5984=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5952 32 rows49297Part3_5952 (by decide +kernel)

private theorem rows49297Part3_6016 : every (fun i => D49297.rowTest (18432+i)) 6016=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 5984 32 rows49297Part3_5984 (by decide +kernel)

private theorem rows49297Part3_6048 : every (fun i => D49297.rowTest (18432+i)) 6048=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 6016 32 rows49297Part3_6016 (by decide +kernel)

private theorem rows49297Part3_6080 : every (fun i => D49297.rowTest (18432+i)) 6080=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 6048 32 rows49297Part3_6048 (by decide +kernel)

private theorem rows49297Part3_6112 : every (fun i => D49297.rowTest (18432+i)) 6112=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 6080 32 rows49297Part3_6080 (by decide +kernel)

theorem rows49297Part3 : every (fun i => D49297.rowTest (18432+i)) 6144=true :=
  block_extend (fun i => D49297.rowTest (18432+i)) 6112 32 rows49297Part3_6112 (by decide +kernel)

#print axioms rows49297Part3


end OMA.SemiMagicCubes.Scale133Local.High
