import Scale133GenusTwo8192P4789Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cover4789_32 : every (D4789.tileCover) 32=true :=
  block_extend (D4789.tileCover) 0 32 (by rfl) (by decide +kernel)

private theorem cover4789_64 : every (D4789.tileCover) 64=true :=
  block_extend (D4789.tileCover) 32 32 cover4789_32 (by decide +kernel)

private theorem cover4789_96 : every (D4789.tileCover) 96=true :=
  block_extend (D4789.tileCover) 64 32 cover4789_64 (by decide +kernel)

private theorem cover4789_128 : every (D4789.tileCover) 128=true :=
  block_extend (D4789.tileCover) 96 32 cover4789_96 (by decide +kernel)

private theorem cover4789_160 : every (D4789.tileCover) 160=true :=
  block_extend (D4789.tileCover) 128 32 cover4789_128 (by decide +kernel)

private theorem cover4789_192 : every (D4789.tileCover) 192=true :=
  block_extend (D4789.tileCover) 160 32 cover4789_160 (by decide +kernel)

private theorem cover4789_224 : every (D4789.tileCover) 224=true :=
  block_extend (D4789.tileCover) 192 32 cover4789_192 (by decide +kernel)

private theorem cover4789_256 : every (D4789.tileCover) 256=true :=
  block_extend (D4789.tileCover) 224 32 cover4789_224 (by decide +kernel)

private theorem cover4789_288 : every (D4789.tileCover) 288=true :=
  block_extend (D4789.tileCover) 256 32 cover4789_256 (by decide +kernel)

private theorem cover4789_320 : every (D4789.tileCover) 320=true :=
  block_extend (D4789.tileCover) 288 32 cover4789_288 (by decide +kernel)

private theorem cover4789_352 : every (D4789.tileCover) 352=true :=
  block_extend (D4789.tileCover) 320 32 cover4789_320 (by decide +kernel)

private theorem cover4789_384 : every (D4789.tileCover) 384=true :=
  block_extend (D4789.tileCover) 352 32 cover4789_352 (by decide +kernel)

private theorem cover4789_416 : every (D4789.tileCover) 416=true :=
  block_extend (D4789.tileCover) 384 32 cover4789_384 (by decide +kernel)

private theorem cover4789_448 : every (D4789.tileCover) 448=true :=
  block_extend (D4789.tileCover) 416 32 cover4789_416 (by decide +kernel)

private theorem cover4789_480 : every (D4789.tileCover) 480=true :=
  block_extend (D4789.tileCover) 448 32 cover4789_448 (by decide +kernel)

private theorem cover4789_512 : every (D4789.tileCover) 512=true :=
  block_extend (D4789.tileCover) 480 32 cover4789_480 (by decide +kernel)

private theorem cover4789_544 : every (D4789.tileCover) 544=true :=
  block_extend (D4789.tileCover) 512 32 cover4789_512 (by decide +kernel)

private theorem cover4789_576 : every (D4789.tileCover) 576=true :=
  block_extend (D4789.tileCover) 544 32 cover4789_544 (by decide +kernel)

private theorem cover4789_608 : every (D4789.tileCover) 608=true :=
  block_extend (D4789.tileCover) 576 32 cover4789_576 (by decide +kernel)

private theorem cover4789_640 : every (D4789.tileCover) 640=true :=
  block_extend (D4789.tileCover) 608 32 cover4789_608 (by decide +kernel)

private theorem cover4789_672 : every (D4789.tileCover) 672=true :=
  block_extend (D4789.tileCover) 640 32 cover4789_640 (by decide +kernel)

private theorem cover4789_704 : every (D4789.tileCover) 704=true :=
  block_extend (D4789.tileCover) 672 32 cover4789_672 (by decide +kernel)

private theorem cover4789_736 : every (D4789.tileCover) 736=true :=
  block_extend (D4789.tileCover) 704 32 cover4789_704 (by decide +kernel)

private theorem cover4789_768 : every (D4789.tileCover) 768=true :=
  block_extend (D4789.tileCover) 736 32 cover4789_736 (by decide +kernel)

private theorem cover4789_800 : every (D4789.tileCover) 800=true :=
  block_extend (D4789.tileCover) 768 32 cover4789_768 (by decide +kernel)

private theorem cover4789_832 : every (D4789.tileCover) 832=true :=
  block_extend (D4789.tileCover) 800 32 cover4789_800 (by decide +kernel)

private theorem cover4789_864 : every (D4789.tileCover) 864=true :=
  block_extend (D4789.tileCover) 832 32 cover4789_832 (by decide +kernel)

private theorem cover4789_896 : every (D4789.tileCover) 896=true :=
  block_extend (D4789.tileCover) 864 32 cover4789_864 (by decide +kernel)

private theorem cover4789_928 : every (D4789.tileCover) 928=true :=
  block_extend (D4789.tileCover) 896 32 cover4789_896 (by decide +kernel)

private theorem cover4789_960 : every (D4789.tileCover) 960=true :=
  block_extend (D4789.tileCover) 928 32 cover4789_928 (by decide +kernel)

private theorem cover4789_992 : every (D4789.tileCover) 992=true :=
  block_extend (D4789.tileCover) 960 32 cover4789_960 (by decide +kernel)

private theorem cover4789_1024 : every (D4789.tileCover) 1024=true :=
  block_extend (D4789.tileCover) 992 32 cover4789_992 (by decide +kernel)

private theorem cover4789_1056 : every (D4789.tileCover) 1056=true :=
  block_extend (D4789.tileCover) 1024 32 cover4789_1024 (by decide +kernel)

private theorem cover4789_1088 : every (D4789.tileCover) 1088=true :=
  block_extend (D4789.tileCover) 1056 32 cover4789_1056 (by decide +kernel)

private theorem cover4789_1120 : every (D4789.tileCover) 1120=true :=
  block_extend (D4789.tileCover) 1088 32 cover4789_1088 (by decide +kernel)

private theorem cover4789_1152 : every (D4789.tileCover) 1152=true :=
  block_extend (D4789.tileCover) 1120 32 cover4789_1120 (by decide +kernel)

private theorem cover4789_1184 : every (D4789.tileCover) 1184=true :=
  block_extend (D4789.tileCover) 1152 32 cover4789_1152 (by decide +kernel)

private theorem cover4789_1216 : every (D4789.tileCover) 1216=true :=
  block_extend (D4789.tileCover) 1184 32 cover4789_1184 (by decide +kernel)

private theorem cover4789_1248 : every (D4789.tileCover) 1248=true :=
  block_extend (D4789.tileCover) 1216 32 cover4789_1216 (by decide +kernel)

private theorem cover4789_1280 : every (D4789.tileCover) 1280=true :=
  block_extend (D4789.tileCover) 1248 32 cover4789_1248 (by decide +kernel)

private theorem cover4789_1312 : every (D4789.tileCover) 1312=true :=
  block_extend (D4789.tileCover) 1280 32 cover4789_1280 (by decide +kernel)

private theorem cover4789_1344 : every (D4789.tileCover) 1344=true :=
  block_extend (D4789.tileCover) 1312 32 cover4789_1312 (by decide +kernel)

private theorem cover4789_1376 : every (D4789.tileCover) 1376=true :=
  block_extend (D4789.tileCover) 1344 32 cover4789_1344 (by decide +kernel)

private theorem cover4789_1408 : every (D4789.tileCover) 1408=true :=
  block_extend (D4789.tileCover) 1376 32 cover4789_1376 (by decide +kernel)

private theorem cover4789_1440 : every (D4789.tileCover) 1440=true :=
  block_extend (D4789.tileCover) 1408 32 cover4789_1408 (by decide +kernel)

private theorem cover4789_1472 : every (D4789.tileCover) 1472=true :=
  block_extend (D4789.tileCover) 1440 32 cover4789_1440 (by decide +kernel)

private theorem cover4789_1504 : every (D4789.tileCover) 1504=true :=
  block_extend (D4789.tileCover) 1472 32 cover4789_1472 (by decide +kernel)

private theorem cover4789_1536 : every (D4789.tileCover) 1536=true :=
  block_extend (D4789.tileCover) 1504 32 cover4789_1504 (by decide +kernel)

private theorem cover4789_1568 : every (D4789.tileCover) 1568=true :=
  block_extend (D4789.tileCover) 1536 32 cover4789_1536 (by decide +kernel)

private theorem cover4789_1600 : every (D4789.tileCover) 1600=true :=
  block_extend (D4789.tileCover) 1568 32 cover4789_1568 (by decide +kernel)

private theorem cover4789_1632 : every (D4789.tileCover) 1632=true :=
  block_extend (D4789.tileCover) 1600 32 cover4789_1600 (by decide +kernel)

private theorem cover4789_1664 : every (D4789.tileCover) 1664=true :=
  block_extend (D4789.tileCover) 1632 32 cover4789_1632 (by decide +kernel)

private theorem cover4789_1696 : every (D4789.tileCover) 1696=true :=
  block_extend (D4789.tileCover) 1664 32 cover4789_1664 (by decide +kernel)

private theorem cover4789_1728 : every (D4789.tileCover) 1728=true :=
  block_extend (D4789.tileCover) 1696 32 cover4789_1696 (by decide +kernel)

private theorem cover4789_1760 : every (D4789.tileCover) 1760=true :=
  block_extend (D4789.tileCover) 1728 32 cover4789_1728 (by decide +kernel)

private theorem cover4789_1792 : every (D4789.tileCover) 1792=true :=
  block_extend (D4789.tileCover) 1760 32 cover4789_1760 (by decide +kernel)

private theorem cover4789_1824 : every (D4789.tileCover) 1824=true :=
  block_extend (D4789.tileCover) 1792 32 cover4789_1792 (by decide +kernel)

private theorem cover4789_1856 : every (D4789.tileCover) 1856=true :=
  block_extend (D4789.tileCover) 1824 32 cover4789_1824 (by decide +kernel)

private theorem cover4789_1888 : every (D4789.tileCover) 1888=true :=
  block_extend (D4789.tileCover) 1856 32 cover4789_1856 (by decide +kernel)

private theorem cover4789_1920 : every (D4789.tileCover) 1920=true :=
  block_extend (D4789.tileCover) 1888 32 cover4789_1888 (by decide +kernel)

private theorem cover4789_1952 : every (D4789.tileCover) 1952=true :=
  block_extend (D4789.tileCover) 1920 32 cover4789_1920 (by decide +kernel)

private theorem cover4789_1984 : every (D4789.tileCover) 1984=true :=
  block_extend (D4789.tileCover) 1952 32 cover4789_1952 (by decide +kernel)

private theorem cover4789_2016 : every (D4789.tileCover) 2016=true :=
  block_extend (D4789.tileCover) 1984 32 cover4789_1984 (by decide +kernel)

private theorem cover4789_2048 : every (D4789.tileCover) 2048=true :=
  block_extend (D4789.tileCover) 2016 32 cover4789_2016 (by decide +kernel)

private theorem cover4789_2080 : every (D4789.tileCover) 2080=true :=
  block_extend (D4789.tileCover) 2048 32 cover4789_2048 (by decide +kernel)

private theorem cover4789_2112 : every (D4789.tileCover) 2112=true :=
  block_extend (D4789.tileCover) 2080 32 cover4789_2080 (by decide +kernel)

private theorem cover4789_2144 : every (D4789.tileCover) 2144=true :=
  block_extend (D4789.tileCover) 2112 32 cover4789_2112 (by decide +kernel)

private theorem cover4789_2176 : every (D4789.tileCover) 2176=true :=
  block_extend (D4789.tileCover) 2144 32 cover4789_2144 (by decide +kernel)

private theorem cover4789_2208 : every (D4789.tileCover) 2208=true :=
  block_extend (D4789.tileCover) 2176 32 cover4789_2176 (by decide +kernel)

private theorem cover4789_2240 : every (D4789.tileCover) 2240=true :=
  block_extend (D4789.tileCover) 2208 32 cover4789_2208 (by decide +kernel)

private theorem cover4789_2272 : every (D4789.tileCover) 2272=true :=
  block_extend (D4789.tileCover) 2240 32 cover4789_2240 (by decide +kernel)

private theorem cover4789_2304 : every (D4789.tileCover) 2304=true :=
  block_extend (D4789.tileCover) 2272 32 cover4789_2272 (by decide +kernel)

private theorem cover4789_2336 : every (D4789.tileCover) 2336=true :=
  block_extend (D4789.tileCover) 2304 32 cover4789_2304 (by decide +kernel)

private theorem cover4789_2368 : every (D4789.tileCover) 2368=true :=
  block_extend (D4789.tileCover) 2336 32 cover4789_2336 (by decide +kernel)

private theorem cover4789_2400 : every (D4789.tileCover) 2400=true :=
  block_extend (D4789.tileCover) 2368 32 cover4789_2368 (by decide +kernel)

private theorem cover4789_2432 : every (D4789.tileCover) 2432=true :=
  block_extend (D4789.tileCover) 2400 32 cover4789_2400 (by decide +kernel)

private theorem cover4789_2464 : every (D4789.tileCover) 2464=true :=
  block_extend (D4789.tileCover) 2432 32 cover4789_2432 (by decide +kernel)

private theorem cover4789_2496 : every (D4789.tileCover) 2496=true :=
  block_extend (D4789.tileCover) 2464 32 cover4789_2464 (by decide +kernel)

private theorem cover4789_2528 : every (D4789.tileCover) 2528=true :=
  block_extend (D4789.tileCover) 2496 32 cover4789_2496 (by decide +kernel)

private theorem cover4789_2560 : every (D4789.tileCover) 2560=true :=
  block_extend (D4789.tileCover) 2528 32 cover4789_2528 (by decide +kernel)

private theorem cover4789_2592 : every (D4789.tileCover) 2592=true :=
  block_extend (D4789.tileCover) 2560 32 cover4789_2560 (by decide +kernel)

private theorem cover4789_2624 : every (D4789.tileCover) 2624=true :=
  block_extend (D4789.tileCover) 2592 32 cover4789_2592 (by decide +kernel)

private theorem cover4789_2656 : every (D4789.tileCover) 2656=true :=
  block_extend (D4789.tileCover) 2624 32 cover4789_2624 (by decide +kernel)

private theorem cover4789_2688 : every (D4789.tileCover) 2688=true :=
  block_extend (D4789.tileCover) 2656 32 cover4789_2656 (by decide +kernel)

private theorem cover4789_2720 : every (D4789.tileCover) 2720=true :=
  block_extend (D4789.tileCover) 2688 32 cover4789_2688 (by decide +kernel)

private theorem cover4789_2752 : every (D4789.tileCover) 2752=true :=
  block_extend (D4789.tileCover) 2720 32 cover4789_2720 (by decide +kernel)

private theorem cover4789_2784 : every (D4789.tileCover) 2784=true :=
  block_extend (D4789.tileCover) 2752 32 cover4789_2752 (by decide +kernel)

private theorem cover4789_2816 : every (D4789.tileCover) 2816=true :=
  block_extend (D4789.tileCover) 2784 32 cover4789_2784 (by decide +kernel)

private theorem cover4789_2848 : every (D4789.tileCover) 2848=true :=
  block_extend (D4789.tileCover) 2816 32 cover4789_2816 (by decide +kernel)

private theorem cover4789_2880 : every (D4789.tileCover) 2880=true :=
  block_extend (D4789.tileCover) 2848 32 cover4789_2848 (by decide +kernel)

private theorem cover4789_2912 : every (D4789.tileCover) 2912=true :=
  block_extend (D4789.tileCover) 2880 32 cover4789_2880 (by decide +kernel)

private theorem cover4789_2944 : every (D4789.tileCover) 2944=true :=
  block_extend (D4789.tileCover) 2912 32 cover4789_2912 (by decide +kernel)

private theorem cover4789_2976 : every (D4789.tileCover) 2976=true :=
  block_extend (D4789.tileCover) 2944 32 cover4789_2944 (by decide +kernel)

private theorem cover4789_3008 : every (D4789.tileCover) 3008=true :=
  block_extend (D4789.tileCover) 2976 32 cover4789_2976 (by decide +kernel)

private theorem cover4789_3040 : every (D4789.tileCover) 3040=true :=
  block_extend (D4789.tileCover) 3008 32 cover4789_3008 (by decide +kernel)

private theorem cover4789_3072 : every (D4789.tileCover) 3072=true :=
  block_extend (D4789.tileCover) 3040 32 cover4789_3040 (by decide +kernel)

private theorem cover4789_3104 : every (D4789.tileCover) 3104=true :=
  block_extend (D4789.tileCover) 3072 32 cover4789_3072 (by decide +kernel)

private theorem cover4789_3136 : every (D4789.tileCover) 3136=true :=
  block_extend (D4789.tileCover) 3104 32 cover4789_3104 (by decide +kernel)

private theorem cover4789_3168 : every (D4789.tileCover) 3168=true :=
  block_extend (D4789.tileCover) 3136 32 cover4789_3136 (by decide +kernel)

private theorem cover4789_3200 : every (D4789.tileCover) 3200=true :=
  block_extend (D4789.tileCover) 3168 32 cover4789_3168 (by decide +kernel)

private theorem cover4789_3232 : every (D4789.tileCover) 3232=true :=
  block_extend (D4789.tileCover) 3200 32 cover4789_3200 (by decide +kernel)

private theorem cover4789_3264 : every (D4789.tileCover) 3264=true :=
  block_extend (D4789.tileCover) 3232 32 cover4789_3232 (by decide +kernel)

private theorem cover4789_3296 : every (D4789.tileCover) 3296=true :=
  block_extend (D4789.tileCover) 3264 32 cover4789_3264 (by decide +kernel)

private theorem cover4789_3328 : every (D4789.tileCover) 3328=true :=
  block_extend (D4789.tileCover) 3296 32 cover4789_3296 (by decide +kernel)

private theorem cover4789_3360 : every (D4789.tileCover) 3360=true :=
  block_extend (D4789.tileCover) 3328 32 cover4789_3328 (by decide +kernel)

private theorem cover4789_3392 : every (D4789.tileCover) 3392=true :=
  block_extend (D4789.tileCover) 3360 32 cover4789_3360 (by decide +kernel)

private theorem cover4789_3424 : every (D4789.tileCover) 3424=true :=
  block_extend (D4789.tileCover) 3392 32 cover4789_3392 (by decide +kernel)

private theorem cover4789_3456 : every (D4789.tileCover) 3456=true :=
  block_extend (D4789.tileCover) 3424 32 cover4789_3424 (by decide +kernel)

private theorem cover4789_3488 : every (D4789.tileCover) 3488=true :=
  block_extend (D4789.tileCover) 3456 32 cover4789_3456 (by decide +kernel)

private theorem cover4789_3520 : every (D4789.tileCover) 3520=true :=
  block_extend (D4789.tileCover) 3488 32 cover4789_3488 (by decide +kernel)

private theorem cover4789_3552 : every (D4789.tileCover) 3552=true :=
  block_extend (D4789.tileCover) 3520 32 cover4789_3520 (by decide +kernel)

private theorem cover4789_3584 : every (D4789.tileCover) 3584=true :=
  block_extend (D4789.tileCover) 3552 32 cover4789_3552 (by decide +kernel)

private theorem cover4789_3616 : every (D4789.tileCover) 3616=true :=
  block_extend (D4789.tileCover) 3584 32 cover4789_3584 (by decide +kernel)

private theorem cover4789_3648 : every (D4789.tileCover) 3648=true :=
  block_extend (D4789.tileCover) 3616 32 cover4789_3616 (by decide +kernel)

private theorem cover4789_3680 : every (D4789.tileCover) 3680=true :=
  block_extend (D4789.tileCover) 3648 32 cover4789_3648 (by decide +kernel)

private theorem cover4789_3712 : every (D4789.tileCover) 3712=true :=
  block_extend (D4789.tileCover) 3680 32 cover4789_3680 (by decide +kernel)

private theorem cover4789_3744 : every (D4789.tileCover) 3744=true :=
  block_extend (D4789.tileCover) 3712 32 cover4789_3712 (by decide +kernel)

private theorem cover4789_3776 : every (D4789.tileCover) 3776=true :=
  block_extend (D4789.tileCover) 3744 32 cover4789_3744 (by decide +kernel)

private theorem cover4789_3808 : every (D4789.tileCover) 3808=true :=
  block_extend (D4789.tileCover) 3776 32 cover4789_3776 (by decide +kernel)

private theorem cover4789_3840 : every (D4789.tileCover) 3840=true :=
  block_extend (D4789.tileCover) 3808 32 cover4789_3808 (by decide +kernel)

private theorem cover4789_3872 : every (D4789.tileCover) 3872=true :=
  block_extend (D4789.tileCover) 3840 32 cover4789_3840 (by decide +kernel)

private theorem cover4789_3904 : every (D4789.tileCover) 3904=true :=
  block_extend (D4789.tileCover) 3872 32 cover4789_3872 (by decide +kernel)

private theorem cover4789_3936 : every (D4789.tileCover) 3936=true :=
  block_extend (D4789.tileCover) 3904 32 cover4789_3904 (by decide +kernel)

private theorem cover4789_3968 : every (D4789.tileCover) 3968=true :=
  block_extend (D4789.tileCover) 3936 32 cover4789_3936 (by decide +kernel)

private theorem cover4789_4000 : every (D4789.tileCover) 4000=true :=
  block_extend (D4789.tileCover) 3968 32 cover4789_3968 (by decide +kernel)

private theorem cover4789_4032 : every (D4789.tileCover) 4032=true :=
  block_extend (D4789.tileCover) 4000 32 cover4789_4000 (by decide +kernel)

private theorem cover4789_4064 : every (D4789.tileCover) 4064=true :=
  block_extend (D4789.tileCover) 4032 32 cover4789_4032 (by decide +kernel)

private theorem cover4789_4096 : every (D4789.tileCover) 4096=true :=
  block_extend (D4789.tileCover) 4064 32 cover4789_4064 (by decide +kernel)

private theorem cover4789_4128 : every (D4789.tileCover) 4128=true :=
  block_extend (D4789.tileCover) 4096 32 cover4789_4096 (by decide +kernel)

private theorem cover4789_4160 : every (D4789.tileCover) 4160=true :=
  block_extend (D4789.tileCover) 4128 32 cover4789_4128 (by decide +kernel)

private theorem cover4789_4192 : every (D4789.tileCover) 4192=true :=
  block_extend (D4789.tileCover) 4160 32 cover4789_4160 (by decide +kernel)

private theorem cover4789_4224 : every (D4789.tileCover) 4224=true :=
  block_extend (D4789.tileCover) 4192 32 cover4789_4192 (by decide +kernel)

private theorem cover4789_4256 : every (D4789.tileCover) 4256=true :=
  block_extend (D4789.tileCover) 4224 32 cover4789_4224 (by decide +kernel)

private theorem cover4789_4288 : every (D4789.tileCover) 4288=true :=
  block_extend (D4789.tileCover) 4256 32 cover4789_4256 (by decide +kernel)

private theorem cover4789_4320 : every (D4789.tileCover) 4320=true :=
  block_extend (D4789.tileCover) 4288 32 cover4789_4288 (by decide +kernel)

private theorem cover4789_4352 : every (D4789.tileCover) 4352=true :=
  block_extend (D4789.tileCover) 4320 32 cover4789_4320 (by decide +kernel)

private theorem cover4789_4384 : every (D4789.tileCover) 4384=true :=
  block_extend (D4789.tileCover) 4352 32 cover4789_4352 (by decide +kernel)

private theorem cover4789_4416 : every (D4789.tileCover) 4416=true :=
  block_extend (D4789.tileCover) 4384 32 cover4789_4384 (by decide +kernel)

private theorem cover4789_4448 : every (D4789.tileCover) 4448=true :=
  block_extend (D4789.tileCover) 4416 32 cover4789_4416 (by decide +kernel)

private theorem cover4789_4480 : every (D4789.tileCover) 4480=true :=
  block_extend (D4789.tileCover) 4448 32 cover4789_4448 (by decide +kernel)

private theorem cover4789_4512 : every (D4789.tileCover) 4512=true :=
  block_extend (D4789.tileCover) 4480 32 cover4789_4480 (by decide +kernel)

private theorem cover4789_4544 : every (D4789.tileCover) 4544=true :=
  block_extend (D4789.tileCover) 4512 32 cover4789_4512 (by decide +kernel)

private theorem cover4789_4576 : every (D4789.tileCover) 4576=true :=
  block_extend (D4789.tileCover) 4544 32 cover4789_4544 (by decide +kernel)

private theorem cover4789_4608 : every (D4789.tileCover) 4608=true :=
  block_extend (D4789.tileCover) 4576 32 cover4789_4576 (by decide +kernel)

private theorem cover4789_4640 : every (D4789.tileCover) 4640=true :=
  block_extend (D4789.tileCover) 4608 32 cover4789_4608 (by decide +kernel)

private theorem cover4789_4672 : every (D4789.tileCover) 4672=true :=
  block_extend (D4789.tileCover) 4640 32 cover4789_4640 (by decide +kernel)

private theorem cover4789_4704 : every (D4789.tileCover) 4704=true :=
  block_extend (D4789.tileCover) 4672 32 cover4789_4672 (by decide +kernel)

private theorem cover4789_4736 : every (D4789.tileCover) 4736=true :=
  block_extend (D4789.tileCover) 4704 32 cover4789_4704 (by decide +kernel)

private theorem cover4789_4768 : every (D4789.tileCover) 4768=true :=
  block_extend (D4789.tileCover) 4736 32 cover4789_4736 (by decide +kernel)

theorem cover4789 : every (D4789.tileCover) 4789=true :=
  block_extend (D4789.tileCover) 4768 21 cover4789_4768 (by decide +kernel)

#print axioms cover4789


end OMA.SemiMagicCubes.Scale133Local.High
