import Scale133GenusTwo8192P4789Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem rows4789_32 : every (D4789.rowTest) 32=true :=
  block_extend (D4789.rowTest) 0 32 (by rfl) (by decide +kernel)

private theorem rows4789_64 : every (D4789.rowTest) 64=true :=
  block_extend (D4789.rowTest) 32 32 rows4789_32 (by decide +kernel)

private theorem rows4789_96 : every (D4789.rowTest) 96=true :=
  block_extend (D4789.rowTest) 64 32 rows4789_64 (by decide +kernel)

private theorem rows4789_128 : every (D4789.rowTest) 128=true :=
  block_extend (D4789.rowTest) 96 32 rows4789_96 (by decide +kernel)

private theorem rows4789_160 : every (D4789.rowTest) 160=true :=
  block_extend (D4789.rowTest) 128 32 rows4789_128 (by decide +kernel)

private theorem rows4789_192 : every (D4789.rowTest) 192=true :=
  block_extend (D4789.rowTest) 160 32 rows4789_160 (by decide +kernel)

private theorem rows4789_224 : every (D4789.rowTest) 224=true :=
  block_extend (D4789.rowTest) 192 32 rows4789_192 (by decide +kernel)

private theorem rows4789_256 : every (D4789.rowTest) 256=true :=
  block_extend (D4789.rowTest) 224 32 rows4789_224 (by decide +kernel)

private theorem rows4789_288 : every (D4789.rowTest) 288=true :=
  block_extend (D4789.rowTest) 256 32 rows4789_256 (by decide +kernel)

private theorem rows4789_320 : every (D4789.rowTest) 320=true :=
  block_extend (D4789.rowTest) 288 32 rows4789_288 (by decide +kernel)

private theorem rows4789_352 : every (D4789.rowTest) 352=true :=
  block_extend (D4789.rowTest) 320 32 rows4789_320 (by decide +kernel)

private theorem rows4789_384 : every (D4789.rowTest) 384=true :=
  block_extend (D4789.rowTest) 352 32 rows4789_352 (by decide +kernel)

private theorem rows4789_416 : every (D4789.rowTest) 416=true :=
  block_extend (D4789.rowTest) 384 32 rows4789_384 (by decide +kernel)

private theorem rows4789_448 : every (D4789.rowTest) 448=true :=
  block_extend (D4789.rowTest) 416 32 rows4789_416 (by decide +kernel)

private theorem rows4789_480 : every (D4789.rowTest) 480=true :=
  block_extend (D4789.rowTest) 448 32 rows4789_448 (by decide +kernel)

private theorem rows4789_512 : every (D4789.rowTest) 512=true :=
  block_extend (D4789.rowTest) 480 32 rows4789_480 (by decide +kernel)

private theorem rows4789_544 : every (D4789.rowTest) 544=true :=
  block_extend (D4789.rowTest) 512 32 rows4789_512 (by decide +kernel)

private theorem rows4789_576 : every (D4789.rowTest) 576=true :=
  block_extend (D4789.rowTest) 544 32 rows4789_544 (by decide +kernel)

private theorem rows4789_608 : every (D4789.rowTest) 608=true :=
  block_extend (D4789.rowTest) 576 32 rows4789_576 (by decide +kernel)

private theorem rows4789_640 : every (D4789.rowTest) 640=true :=
  block_extend (D4789.rowTest) 608 32 rows4789_608 (by decide +kernel)

private theorem rows4789_672 : every (D4789.rowTest) 672=true :=
  block_extend (D4789.rowTest) 640 32 rows4789_640 (by decide +kernel)

private theorem rows4789_704 : every (D4789.rowTest) 704=true :=
  block_extend (D4789.rowTest) 672 32 rows4789_672 (by decide +kernel)

private theorem rows4789_736 : every (D4789.rowTest) 736=true :=
  block_extend (D4789.rowTest) 704 32 rows4789_704 (by decide +kernel)

private theorem rows4789_768 : every (D4789.rowTest) 768=true :=
  block_extend (D4789.rowTest) 736 32 rows4789_736 (by decide +kernel)

private theorem rows4789_800 : every (D4789.rowTest) 800=true :=
  block_extend (D4789.rowTest) 768 32 rows4789_768 (by decide +kernel)

private theorem rows4789_832 : every (D4789.rowTest) 832=true :=
  block_extend (D4789.rowTest) 800 32 rows4789_800 (by decide +kernel)

private theorem rows4789_864 : every (D4789.rowTest) 864=true :=
  block_extend (D4789.rowTest) 832 32 rows4789_832 (by decide +kernel)

private theorem rows4789_896 : every (D4789.rowTest) 896=true :=
  block_extend (D4789.rowTest) 864 32 rows4789_864 (by decide +kernel)

private theorem rows4789_928 : every (D4789.rowTest) 928=true :=
  block_extend (D4789.rowTest) 896 32 rows4789_896 (by decide +kernel)

private theorem rows4789_960 : every (D4789.rowTest) 960=true :=
  block_extend (D4789.rowTest) 928 32 rows4789_928 (by decide +kernel)

private theorem rows4789_992 : every (D4789.rowTest) 992=true :=
  block_extend (D4789.rowTest) 960 32 rows4789_960 (by decide +kernel)

private theorem rows4789_1024 : every (D4789.rowTest) 1024=true :=
  block_extend (D4789.rowTest) 992 32 rows4789_992 (by decide +kernel)

private theorem rows4789_1056 : every (D4789.rowTest) 1056=true :=
  block_extend (D4789.rowTest) 1024 32 rows4789_1024 (by decide +kernel)

private theorem rows4789_1088 : every (D4789.rowTest) 1088=true :=
  block_extend (D4789.rowTest) 1056 32 rows4789_1056 (by decide +kernel)

private theorem rows4789_1120 : every (D4789.rowTest) 1120=true :=
  block_extend (D4789.rowTest) 1088 32 rows4789_1088 (by decide +kernel)

private theorem rows4789_1152 : every (D4789.rowTest) 1152=true :=
  block_extend (D4789.rowTest) 1120 32 rows4789_1120 (by decide +kernel)

private theorem rows4789_1184 : every (D4789.rowTest) 1184=true :=
  block_extend (D4789.rowTest) 1152 32 rows4789_1152 (by decide +kernel)

private theorem rows4789_1216 : every (D4789.rowTest) 1216=true :=
  block_extend (D4789.rowTest) 1184 32 rows4789_1184 (by decide +kernel)

private theorem rows4789_1248 : every (D4789.rowTest) 1248=true :=
  block_extend (D4789.rowTest) 1216 32 rows4789_1216 (by decide +kernel)

private theorem rows4789_1280 : every (D4789.rowTest) 1280=true :=
  block_extend (D4789.rowTest) 1248 32 rows4789_1248 (by decide +kernel)

private theorem rows4789_1312 : every (D4789.rowTest) 1312=true :=
  block_extend (D4789.rowTest) 1280 32 rows4789_1280 (by decide +kernel)

private theorem rows4789_1344 : every (D4789.rowTest) 1344=true :=
  block_extend (D4789.rowTest) 1312 32 rows4789_1312 (by decide +kernel)

private theorem rows4789_1376 : every (D4789.rowTest) 1376=true :=
  block_extend (D4789.rowTest) 1344 32 rows4789_1344 (by decide +kernel)

private theorem rows4789_1408 : every (D4789.rowTest) 1408=true :=
  block_extend (D4789.rowTest) 1376 32 rows4789_1376 (by decide +kernel)

private theorem rows4789_1440 : every (D4789.rowTest) 1440=true :=
  block_extend (D4789.rowTest) 1408 32 rows4789_1408 (by decide +kernel)

private theorem rows4789_1472 : every (D4789.rowTest) 1472=true :=
  block_extend (D4789.rowTest) 1440 32 rows4789_1440 (by decide +kernel)

private theorem rows4789_1504 : every (D4789.rowTest) 1504=true :=
  block_extend (D4789.rowTest) 1472 32 rows4789_1472 (by decide +kernel)

private theorem rows4789_1536 : every (D4789.rowTest) 1536=true :=
  block_extend (D4789.rowTest) 1504 32 rows4789_1504 (by decide +kernel)

private theorem rows4789_1568 : every (D4789.rowTest) 1568=true :=
  block_extend (D4789.rowTest) 1536 32 rows4789_1536 (by decide +kernel)

private theorem rows4789_1600 : every (D4789.rowTest) 1600=true :=
  block_extend (D4789.rowTest) 1568 32 rows4789_1568 (by decide +kernel)

private theorem rows4789_1632 : every (D4789.rowTest) 1632=true :=
  block_extend (D4789.rowTest) 1600 32 rows4789_1600 (by decide +kernel)

private theorem rows4789_1664 : every (D4789.rowTest) 1664=true :=
  block_extend (D4789.rowTest) 1632 32 rows4789_1632 (by decide +kernel)

private theorem rows4789_1696 : every (D4789.rowTest) 1696=true :=
  block_extend (D4789.rowTest) 1664 32 rows4789_1664 (by decide +kernel)

private theorem rows4789_1728 : every (D4789.rowTest) 1728=true :=
  block_extend (D4789.rowTest) 1696 32 rows4789_1696 (by decide +kernel)

private theorem rows4789_1760 : every (D4789.rowTest) 1760=true :=
  block_extend (D4789.rowTest) 1728 32 rows4789_1728 (by decide +kernel)

private theorem rows4789_1792 : every (D4789.rowTest) 1792=true :=
  block_extend (D4789.rowTest) 1760 32 rows4789_1760 (by decide +kernel)

private theorem rows4789_1824 : every (D4789.rowTest) 1824=true :=
  block_extend (D4789.rowTest) 1792 32 rows4789_1792 (by decide +kernel)

private theorem rows4789_1856 : every (D4789.rowTest) 1856=true :=
  block_extend (D4789.rowTest) 1824 32 rows4789_1824 (by decide +kernel)

private theorem rows4789_1888 : every (D4789.rowTest) 1888=true :=
  block_extend (D4789.rowTest) 1856 32 rows4789_1856 (by decide +kernel)

private theorem rows4789_1920 : every (D4789.rowTest) 1920=true :=
  block_extend (D4789.rowTest) 1888 32 rows4789_1888 (by decide +kernel)

private theorem rows4789_1952 : every (D4789.rowTest) 1952=true :=
  block_extend (D4789.rowTest) 1920 32 rows4789_1920 (by decide +kernel)

private theorem rows4789_1984 : every (D4789.rowTest) 1984=true :=
  block_extend (D4789.rowTest) 1952 32 rows4789_1952 (by decide +kernel)

private theorem rows4789_2016 : every (D4789.rowTest) 2016=true :=
  block_extend (D4789.rowTest) 1984 32 rows4789_1984 (by decide +kernel)

private theorem rows4789_2048 : every (D4789.rowTest) 2048=true :=
  block_extend (D4789.rowTest) 2016 32 rows4789_2016 (by decide +kernel)

private theorem rows4789_2080 : every (D4789.rowTest) 2080=true :=
  block_extend (D4789.rowTest) 2048 32 rows4789_2048 (by decide +kernel)

private theorem rows4789_2112 : every (D4789.rowTest) 2112=true :=
  block_extend (D4789.rowTest) 2080 32 rows4789_2080 (by decide +kernel)

private theorem rows4789_2144 : every (D4789.rowTest) 2144=true :=
  block_extend (D4789.rowTest) 2112 32 rows4789_2112 (by decide +kernel)

private theorem rows4789_2176 : every (D4789.rowTest) 2176=true :=
  block_extend (D4789.rowTest) 2144 32 rows4789_2144 (by decide +kernel)

private theorem rows4789_2208 : every (D4789.rowTest) 2208=true :=
  block_extend (D4789.rowTest) 2176 32 rows4789_2176 (by decide +kernel)

private theorem rows4789_2240 : every (D4789.rowTest) 2240=true :=
  block_extend (D4789.rowTest) 2208 32 rows4789_2208 (by decide +kernel)

private theorem rows4789_2272 : every (D4789.rowTest) 2272=true :=
  block_extend (D4789.rowTest) 2240 32 rows4789_2240 (by decide +kernel)

private theorem rows4789_2304 : every (D4789.rowTest) 2304=true :=
  block_extend (D4789.rowTest) 2272 32 rows4789_2272 (by decide +kernel)

private theorem rows4789_2336 : every (D4789.rowTest) 2336=true :=
  block_extend (D4789.rowTest) 2304 32 rows4789_2304 (by decide +kernel)

private theorem rows4789_2368 : every (D4789.rowTest) 2368=true :=
  block_extend (D4789.rowTest) 2336 32 rows4789_2336 (by decide +kernel)

private theorem rows4789_2400 : every (D4789.rowTest) 2400=true :=
  block_extend (D4789.rowTest) 2368 32 rows4789_2368 (by decide +kernel)

private theorem rows4789_2432 : every (D4789.rowTest) 2432=true :=
  block_extend (D4789.rowTest) 2400 32 rows4789_2400 (by decide +kernel)

private theorem rows4789_2464 : every (D4789.rowTest) 2464=true :=
  block_extend (D4789.rowTest) 2432 32 rows4789_2432 (by decide +kernel)

private theorem rows4789_2496 : every (D4789.rowTest) 2496=true :=
  block_extend (D4789.rowTest) 2464 32 rows4789_2464 (by decide +kernel)

private theorem rows4789_2528 : every (D4789.rowTest) 2528=true :=
  block_extend (D4789.rowTest) 2496 32 rows4789_2496 (by decide +kernel)

private theorem rows4789_2560 : every (D4789.rowTest) 2560=true :=
  block_extend (D4789.rowTest) 2528 32 rows4789_2528 (by decide +kernel)

private theorem rows4789_2592 : every (D4789.rowTest) 2592=true :=
  block_extend (D4789.rowTest) 2560 32 rows4789_2560 (by decide +kernel)

private theorem rows4789_2624 : every (D4789.rowTest) 2624=true :=
  block_extend (D4789.rowTest) 2592 32 rows4789_2592 (by decide +kernel)

private theorem rows4789_2656 : every (D4789.rowTest) 2656=true :=
  block_extend (D4789.rowTest) 2624 32 rows4789_2624 (by decide +kernel)

private theorem rows4789_2688 : every (D4789.rowTest) 2688=true :=
  block_extend (D4789.rowTest) 2656 32 rows4789_2656 (by decide +kernel)

private theorem rows4789_2720 : every (D4789.rowTest) 2720=true :=
  block_extend (D4789.rowTest) 2688 32 rows4789_2688 (by decide +kernel)

private theorem rows4789_2752 : every (D4789.rowTest) 2752=true :=
  block_extend (D4789.rowTest) 2720 32 rows4789_2720 (by decide +kernel)

private theorem rows4789_2784 : every (D4789.rowTest) 2784=true :=
  block_extend (D4789.rowTest) 2752 32 rows4789_2752 (by decide +kernel)

private theorem rows4789_2816 : every (D4789.rowTest) 2816=true :=
  block_extend (D4789.rowTest) 2784 32 rows4789_2784 (by decide +kernel)

private theorem rows4789_2848 : every (D4789.rowTest) 2848=true :=
  block_extend (D4789.rowTest) 2816 32 rows4789_2816 (by decide +kernel)

private theorem rows4789_2880 : every (D4789.rowTest) 2880=true :=
  block_extend (D4789.rowTest) 2848 32 rows4789_2848 (by decide +kernel)

private theorem rows4789_2912 : every (D4789.rowTest) 2912=true :=
  block_extend (D4789.rowTest) 2880 32 rows4789_2880 (by decide +kernel)

private theorem rows4789_2944 : every (D4789.rowTest) 2944=true :=
  block_extend (D4789.rowTest) 2912 32 rows4789_2912 (by decide +kernel)

private theorem rows4789_2976 : every (D4789.rowTest) 2976=true :=
  block_extend (D4789.rowTest) 2944 32 rows4789_2944 (by decide +kernel)

private theorem rows4789_3008 : every (D4789.rowTest) 3008=true :=
  block_extend (D4789.rowTest) 2976 32 rows4789_2976 (by decide +kernel)

private theorem rows4789_3040 : every (D4789.rowTest) 3040=true :=
  block_extend (D4789.rowTest) 3008 32 rows4789_3008 (by decide +kernel)

private theorem rows4789_3072 : every (D4789.rowTest) 3072=true :=
  block_extend (D4789.rowTest) 3040 32 rows4789_3040 (by decide +kernel)

private theorem rows4789_3104 : every (D4789.rowTest) 3104=true :=
  block_extend (D4789.rowTest) 3072 32 rows4789_3072 (by decide +kernel)

private theorem rows4789_3136 : every (D4789.rowTest) 3136=true :=
  block_extend (D4789.rowTest) 3104 32 rows4789_3104 (by decide +kernel)

private theorem rows4789_3168 : every (D4789.rowTest) 3168=true :=
  block_extend (D4789.rowTest) 3136 32 rows4789_3136 (by decide +kernel)

private theorem rows4789_3200 : every (D4789.rowTest) 3200=true :=
  block_extend (D4789.rowTest) 3168 32 rows4789_3168 (by decide +kernel)

private theorem rows4789_3232 : every (D4789.rowTest) 3232=true :=
  block_extend (D4789.rowTest) 3200 32 rows4789_3200 (by decide +kernel)

private theorem rows4789_3264 : every (D4789.rowTest) 3264=true :=
  block_extend (D4789.rowTest) 3232 32 rows4789_3232 (by decide +kernel)

private theorem rows4789_3296 : every (D4789.rowTest) 3296=true :=
  block_extend (D4789.rowTest) 3264 32 rows4789_3264 (by decide +kernel)

private theorem rows4789_3328 : every (D4789.rowTest) 3328=true :=
  block_extend (D4789.rowTest) 3296 32 rows4789_3296 (by decide +kernel)

private theorem rows4789_3360 : every (D4789.rowTest) 3360=true :=
  block_extend (D4789.rowTest) 3328 32 rows4789_3328 (by decide +kernel)

private theorem rows4789_3392 : every (D4789.rowTest) 3392=true :=
  block_extend (D4789.rowTest) 3360 32 rows4789_3360 (by decide +kernel)

private theorem rows4789_3424 : every (D4789.rowTest) 3424=true :=
  block_extend (D4789.rowTest) 3392 32 rows4789_3392 (by decide +kernel)

private theorem rows4789_3456 : every (D4789.rowTest) 3456=true :=
  block_extend (D4789.rowTest) 3424 32 rows4789_3424 (by decide +kernel)

private theorem rows4789_3488 : every (D4789.rowTest) 3488=true :=
  block_extend (D4789.rowTest) 3456 32 rows4789_3456 (by decide +kernel)

private theorem rows4789_3520 : every (D4789.rowTest) 3520=true :=
  block_extend (D4789.rowTest) 3488 32 rows4789_3488 (by decide +kernel)

private theorem rows4789_3552 : every (D4789.rowTest) 3552=true :=
  block_extend (D4789.rowTest) 3520 32 rows4789_3520 (by decide +kernel)

private theorem rows4789_3584 : every (D4789.rowTest) 3584=true :=
  block_extend (D4789.rowTest) 3552 32 rows4789_3552 (by decide +kernel)

private theorem rows4789_3616 : every (D4789.rowTest) 3616=true :=
  block_extend (D4789.rowTest) 3584 32 rows4789_3584 (by decide +kernel)

private theorem rows4789_3648 : every (D4789.rowTest) 3648=true :=
  block_extend (D4789.rowTest) 3616 32 rows4789_3616 (by decide +kernel)

private theorem rows4789_3680 : every (D4789.rowTest) 3680=true :=
  block_extend (D4789.rowTest) 3648 32 rows4789_3648 (by decide +kernel)

private theorem rows4789_3712 : every (D4789.rowTest) 3712=true :=
  block_extend (D4789.rowTest) 3680 32 rows4789_3680 (by decide +kernel)

private theorem rows4789_3744 : every (D4789.rowTest) 3744=true :=
  block_extend (D4789.rowTest) 3712 32 rows4789_3712 (by decide +kernel)

private theorem rows4789_3776 : every (D4789.rowTest) 3776=true :=
  block_extend (D4789.rowTest) 3744 32 rows4789_3744 (by decide +kernel)

private theorem rows4789_3808 : every (D4789.rowTest) 3808=true :=
  block_extend (D4789.rowTest) 3776 32 rows4789_3776 (by decide +kernel)

private theorem rows4789_3840 : every (D4789.rowTest) 3840=true :=
  block_extend (D4789.rowTest) 3808 32 rows4789_3808 (by decide +kernel)

private theorem rows4789_3872 : every (D4789.rowTest) 3872=true :=
  block_extend (D4789.rowTest) 3840 32 rows4789_3840 (by decide +kernel)

private theorem rows4789_3904 : every (D4789.rowTest) 3904=true :=
  block_extend (D4789.rowTest) 3872 32 rows4789_3872 (by decide +kernel)

private theorem rows4789_3936 : every (D4789.rowTest) 3936=true :=
  block_extend (D4789.rowTest) 3904 32 rows4789_3904 (by decide +kernel)

private theorem rows4789_3968 : every (D4789.rowTest) 3968=true :=
  block_extend (D4789.rowTest) 3936 32 rows4789_3936 (by decide +kernel)

private theorem rows4789_4000 : every (D4789.rowTest) 4000=true :=
  block_extend (D4789.rowTest) 3968 32 rows4789_3968 (by decide +kernel)

private theorem rows4789_4032 : every (D4789.rowTest) 4032=true :=
  block_extend (D4789.rowTest) 4000 32 rows4789_4000 (by decide +kernel)

private theorem rows4789_4064 : every (D4789.rowTest) 4064=true :=
  block_extend (D4789.rowTest) 4032 32 rows4789_4032 (by decide +kernel)

private theorem rows4789_4096 : every (D4789.rowTest) 4096=true :=
  block_extend (D4789.rowTest) 4064 32 rows4789_4064 (by decide +kernel)

private theorem rows4789_4128 : every (D4789.rowTest) 4128=true :=
  block_extend (D4789.rowTest) 4096 32 rows4789_4096 (by decide +kernel)

private theorem rows4789_4160 : every (D4789.rowTest) 4160=true :=
  block_extend (D4789.rowTest) 4128 32 rows4789_4128 (by decide +kernel)

private theorem rows4789_4192 : every (D4789.rowTest) 4192=true :=
  block_extend (D4789.rowTest) 4160 32 rows4789_4160 (by decide +kernel)

private theorem rows4789_4224 : every (D4789.rowTest) 4224=true :=
  block_extend (D4789.rowTest) 4192 32 rows4789_4192 (by decide +kernel)

private theorem rows4789_4256 : every (D4789.rowTest) 4256=true :=
  block_extend (D4789.rowTest) 4224 32 rows4789_4224 (by decide +kernel)

private theorem rows4789_4288 : every (D4789.rowTest) 4288=true :=
  block_extend (D4789.rowTest) 4256 32 rows4789_4256 (by decide +kernel)

private theorem rows4789_4320 : every (D4789.rowTest) 4320=true :=
  block_extend (D4789.rowTest) 4288 32 rows4789_4288 (by decide +kernel)

private theorem rows4789_4352 : every (D4789.rowTest) 4352=true :=
  block_extend (D4789.rowTest) 4320 32 rows4789_4320 (by decide +kernel)

private theorem rows4789_4384 : every (D4789.rowTest) 4384=true :=
  block_extend (D4789.rowTest) 4352 32 rows4789_4352 (by decide +kernel)

private theorem rows4789_4416 : every (D4789.rowTest) 4416=true :=
  block_extend (D4789.rowTest) 4384 32 rows4789_4384 (by decide +kernel)

private theorem rows4789_4448 : every (D4789.rowTest) 4448=true :=
  block_extend (D4789.rowTest) 4416 32 rows4789_4416 (by decide +kernel)

private theorem rows4789_4480 : every (D4789.rowTest) 4480=true :=
  block_extend (D4789.rowTest) 4448 32 rows4789_4448 (by decide +kernel)

private theorem rows4789_4512 : every (D4789.rowTest) 4512=true :=
  block_extend (D4789.rowTest) 4480 32 rows4789_4480 (by decide +kernel)

private theorem rows4789_4544 : every (D4789.rowTest) 4544=true :=
  block_extend (D4789.rowTest) 4512 32 rows4789_4512 (by decide +kernel)

private theorem rows4789_4576 : every (D4789.rowTest) 4576=true :=
  block_extend (D4789.rowTest) 4544 32 rows4789_4544 (by decide +kernel)

private theorem rows4789_4608 : every (D4789.rowTest) 4608=true :=
  block_extend (D4789.rowTest) 4576 32 rows4789_4576 (by decide +kernel)

private theorem rows4789_4640 : every (D4789.rowTest) 4640=true :=
  block_extend (D4789.rowTest) 4608 32 rows4789_4608 (by decide +kernel)

private theorem rows4789_4672 : every (D4789.rowTest) 4672=true :=
  block_extend (D4789.rowTest) 4640 32 rows4789_4640 (by decide +kernel)

private theorem rows4789_4704 : every (D4789.rowTest) 4704=true :=
  block_extend (D4789.rowTest) 4672 32 rows4789_4672 (by decide +kernel)

private theorem rows4789_4736 : every (D4789.rowTest) 4736=true :=
  block_extend (D4789.rowTest) 4704 32 rows4789_4704 (by decide +kernel)

private theorem rows4789_4768 : every (D4789.rowTest) 4768=true :=
  block_extend (D4789.rowTest) 4736 32 rows4789_4736 (by decide +kernel)

theorem rows4789 : every (D4789.rowTest) 4789=true :=
  block_extend (D4789.rowTest) 4768 21 rows4789_4768 (by decide +kernel)

#print axioms rows4789


end OMA.SemiMagicCubes.Scale133Local.High
