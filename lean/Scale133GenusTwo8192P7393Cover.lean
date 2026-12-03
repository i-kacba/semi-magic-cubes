import Scale133GenusTwo8192P7393Data

namespace OMA.SemiMagicCubes.Scale133Local.High

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem cover7393_32 : every (D7393.tileCover) 32=true :=
  block_extend (D7393.tileCover) 0 32 (by rfl) (by decide +kernel)

private theorem cover7393_64 : every (D7393.tileCover) 64=true :=
  block_extend (D7393.tileCover) 32 32 cover7393_32 (by decide +kernel)

private theorem cover7393_96 : every (D7393.tileCover) 96=true :=
  block_extend (D7393.tileCover) 64 32 cover7393_64 (by decide +kernel)

private theorem cover7393_128 : every (D7393.tileCover) 128=true :=
  block_extend (D7393.tileCover) 96 32 cover7393_96 (by decide +kernel)

private theorem cover7393_160 : every (D7393.tileCover) 160=true :=
  block_extend (D7393.tileCover) 128 32 cover7393_128 (by decide +kernel)

private theorem cover7393_192 : every (D7393.tileCover) 192=true :=
  block_extend (D7393.tileCover) 160 32 cover7393_160 (by decide +kernel)

private theorem cover7393_224 : every (D7393.tileCover) 224=true :=
  block_extend (D7393.tileCover) 192 32 cover7393_192 (by decide +kernel)

private theorem cover7393_256 : every (D7393.tileCover) 256=true :=
  block_extend (D7393.tileCover) 224 32 cover7393_224 (by decide +kernel)

private theorem cover7393_288 : every (D7393.tileCover) 288=true :=
  block_extend (D7393.tileCover) 256 32 cover7393_256 (by decide +kernel)

private theorem cover7393_320 : every (D7393.tileCover) 320=true :=
  block_extend (D7393.tileCover) 288 32 cover7393_288 (by decide +kernel)

private theorem cover7393_352 : every (D7393.tileCover) 352=true :=
  block_extend (D7393.tileCover) 320 32 cover7393_320 (by decide +kernel)

private theorem cover7393_384 : every (D7393.tileCover) 384=true :=
  block_extend (D7393.tileCover) 352 32 cover7393_352 (by decide +kernel)

private theorem cover7393_416 : every (D7393.tileCover) 416=true :=
  block_extend (D7393.tileCover) 384 32 cover7393_384 (by decide +kernel)

private theorem cover7393_448 : every (D7393.tileCover) 448=true :=
  block_extend (D7393.tileCover) 416 32 cover7393_416 (by decide +kernel)

private theorem cover7393_480 : every (D7393.tileCover) 480=true :=
  block_extend (D7393.tileCover) 448 32 cover7393_448 (by decide +kernel)

private theorem cover7393_512 : every (D7393.tileCover) 512=true :=
  block_extend (D7393.tileCover) 480 32 cover7393_480 (by decide +kernel)

private theorem cover7393_544 : every (D7393.tileCover) 544=true :=
  block_extend (D7393.tileCover) 512 32 cover7393_512 (by decide +kernel)

private theorem cover7393_576 : every (D7393.tileCover) 576=true :=
  block_extend (D7393.tileCover) 544 32 cover7393_544 (by decide +kernel)

private theorem cover7393_608 : every (D7393.tileCover) 608=true :=
  block_extend (D7393.tileCover) 576 32 cover7393_576 (by decide +kernel)

private theorem cover7393_640 : every (D7393.tileCover) 640=true :=
  block_extend (D7393.tileCover) 608 32 cover7393_608 (by decide +kernel)

private theorem cover7393_672 : every (D7393.tileCover) 672=true :=
  block_extend (D7393.tileCover) 640 32 cover7393_640 (by decide +kernel)

private theorem cover7393_704 : every (D7393.tileCover) 704=true :=
  block_extend (D7393.tileCover) 672 32 cover7393_672 (by decide +kernel)

private theorem cover7393_736 : every (D7393.tileCover) 736=true :=
  block_extend (D7393.tileCover) 704 32 cover7393_704 (by decide +kernel)

private theorem cover7393_768 : every (D7393.tileCover) 768=true :=
  block_extend (D7393.tileCover) 736 32 cover7393_736 (by decide +kernel)

private theorem cover7393_800 : every (D7393.tileCover) 800=true :=
  block_extend (D7393.tileCover) 768 32 cover7393_768 (by decide +kernel)

private theorem cover7393_832 : every (D7393.tileCover) 832=true :=
  block_extend (D7393.tileCover) 800 32 cover7393_800 (by decide +kernel)

private theorem cover7393_864 : every (D7393.tileCover) 864=true :=
  block_extend (D7393.tileCover) 832 32 cover7393_832 (by decide +kernel)

private theorem cover7393_896 : every (D7393.tileCover) 896=true :=
  block_extend (D7393.tileCover) 864 32 cover7393_864 (by decide +kernel)

private theorem cover7393_928 : every (D7393.tileCover) 928=true :=
  block_extend (D7393.tileCover) 896 32 cover7393_896 (by decide +kernel)

private theorem cover7393_960 : every (D7393.tileCover) 960=true :=
  block_extend (D7393.tileCover) 928 32 cover7393_928 (by decide +kernel)

private theorem cover7393_992 : every (D7393.tileCover) 992=true :=
  block_extend (D7393.tileCover) 960 32 cover7393_960 (by decide +kernel)

private theorem cover7393_1024 : every (D7393.tileCover) 1024=true :=
  block_extend (D7393.tileCover) 992 32 cover7393_992 (by decide +kernel)

private theorem cover7393_1056 : every (D7393.tileCover) 1056=true :=
  block_extend (D7393.tileCover) 1024 32 cover7393_1024 (by decide +kernel)

private theorem cover7393_1088 : every (D7393.tileCover) 1088=true :=
  block_extend (D7393.tileCover) 1056 32 cover7393_1056 (by decide +kernel)

private theorem cover7393_1120 : every (D7393.tileCover) 1120=true :=
  block_extend (D7393.tileCover) 1088 32 cover7393_1088 (by decide +kernel)

private theorem cover7393_1152 : every (D7393.tileCover) 1152=true :=
  block_extend (D7393.tileCover) 1120 32 cover7393_1120 (by decide +kernel)

private theorem cover7393_1184 : every (D7393.tileCover) 1184=true :=
  block_extend (D7393.tileCover) 1152 32 cover7393_1152 (by decide +kernel)

private theorem cover7393_1216 : every (D7393.tileCover) 1216=true :=
  block_extend (D7393.tileCover) 1184 32 cover7393_1184 (by decide +kernel)

private theorem cover7393_1248 : every (D7393.tileCover) 1248=true :=
  block_extend (D7393.tileCover) 1216 32 cover7393_1216 (by decide +kernel)

private theorem cover7393_1280 : every (D7393.tileCover) 1280=true :=
  block_extend (D7393.tileCover) 1248 32 cover7393_1248 (by decide +kernel)

private theorem cover7393_1312 : every (D7393.tileCover) 1312=true :=
  block_extend (D7393.tileCover) 1280 32 cover7393_1280 (by decide +kernel)

private theorem cover7393_1344 : every (D7393.tileCover) 1344=true :=
  block_extend (D7393.tileCover) 1312 32 cover7393_1312 (by decide +kernel)

private theorem cover7393_1376 : every (D7393.tileCover) 1376=true :=
  block_extend (D7393.tileCover) 1344 32 cover7393_1344 (by decide +kernel)

private theorem cover7393_1408 : every (D7393.tileCover) 1408=true :=
  block_extend (D7393.tileCover) 1376 32 cover7393_1376 (by decide +kernel)

private theorem cover7393_1440 : every (D7393.tileCover) 1440=true :=
  block_extend (D7393.tileCover) 1408 32 cover7393_1408 (by decide +kernel)

private theorem cover7393_1472 : every (D7393.tileCover) 1472=true :=
  block_extend (D7393.tileCover) 1440 32 cover7393_1440 (by decide +kernel)

private theorem cover7393_1504 : every (D7393.tileCover) 1504=true :=
  block_extend (D7393.tileCover) 1472 32 cover7393_1472 (by decide +kernel)

private theorem cover7393_1536 : every (D7393.tileCover) 1536=true :=
  block_extend (D7393.tileCover) 1504 32 cover7393_1504 (by decide +kernel)

private theorem cover7393_1568 : every (D7393.tileCover) 1568=true :=
  block_extend (D7393.tileCover) 1536 32 cover7393_1536 (by decide +kernel)

private theorem cover7393_1600 : every (D7393.tileCover) 1600=true :=
  block_extend (D7393.tileCover) 1568 32 cover7393_1568 (by decide +kernel)

private theorem cover7393_1632 : every (D7393.tileCover) 1632=true :=
  block_extend (D7393.tileCover) 1600 32 cover7393_1600 (by decide +kernel)

private theorem cover7393_1664 : every (D7393.tileCover) 1664=true :=
  block_extend (D7393.tileCover) 1632 32 cover7393_1632 (by decide +kernel)

private theorem cover7393_1696 : every (D7393.tileCover) 1696=true :=
  block_extend (D7393.tileCover) 1664 32 cover7393_1664 (by decide +kernel)

private theorem cover7393_1728 : every (D7393.tileCover) 1728=true :=
  block_extend (D7393.tileCover) 1696 32 cover7393_1696 (by decide +kernel)

private theorem cover7393_1760 : every (D7393.tileCover) 1760=true :=
  block_extend (D7393.tileCover) 1728 32 cover7393_1728 (by decide +kernel)

private theorem cover7393_1792 : every (D7393.tileCover) 1792=true :=
  block_extend (D7393.tileCover) 1760 32 cover7393_1760 (by decide +kernel)

private theorem cover7393_1824 : every (D7393.tileCover) 1824=true :=
  block_extend (D7393.tileCover) 1792 32 cover7393_1792 (by decide +kernel)

private theorem cover7393_1856 : every (D7393.tileCover) 1856=true :=
  block_extend (D7393.tileCover) 1824 32 cover7393_1824 (by decide +kernel)

private theorem cover7393_1888 : every (D7393.tileCover) 1888=true :=
  block_extend (D7393.tileCover) 1856 32 cover7393_1856 (by decide +kernel)

private theorem cover7393_1920 : every (D7393.tileCover) 1920=true :=
  block_extend (D7393.tileCover) 1888 32 cover7393_1888 (by decide +kernel)

private theorem cover7393_1952 : every (D7393.tileCover) 1952=true :=
  block_extend (D7393.tileCover) 1920 32 cover7393_1920 (by decide +kernel)

private theorem cover7393_1984 : every (D7393.tileCover) 1984=true :=
  block_extend (D7393.tileCover) 1952 32 cover7393_1952 (by decide +kernel)

private theorem cover7393_2016 : every (D7393.tileCover) 2016=true :=
  block_extend (D7393.tileCover) 1984 32 cover7393_1984 (by decide +kernel)

private theorem cover7393_2048 : every (D7393.tileCover) 2048=true :=
  block_extend (D7393.tileCover) 2016 32 cover7393_2016 (by decide +kernel)

private theorem cover7393_2080 : every (D7393.tileCover) 2080=true :=
  block_extend (D7393.tileCover) 2048 32 cover7393_2048 (by decide +kernel)

private theorem cover7393_2112 : every (D7393.tileCover) 2112=true :=
  block_extend (D7393.tileCover) 2080 32 cover7393_2080 (by decide +kernel)

private theorem cover7393_2144 : every (D7393.tileCover) 2144=true :=
  block_extend (D7393.tileCover) 2112 32 cover7393_2112 (by decide +kernel)

private theorem cover7393_2176 : every (D7393.tileCover) 2176=true :=
  block_extend (D7393.tileCover) 2144 32 cover7393_2144 (by decide +kernel)

private theorem cover7393_2208 : every (D7393.tileCover) 2208=true :=
  block_extend (D7393.tileCover) 2176 32 cover7393_2176 (by decide +kernel)

private theorem cover7393_2240 : every (D7393.tileCover) 2240=true :=
  block_extend (D7393.tileCover) 2208 32 cover7393_2208 (by decide +kernel)

private theorem cover7393_2272 : every (D7393.tileCover) 2272=true :=
  block_extend (D7393.tileCover) 2240 32 cover7393_2240 (by decide +kernel)

private theorem cover7393_2304 : every (D7393.tileCover) 2304=true :=
  block_extend (D7393.tileCover) 2272 32 cover7393_2272 (by decide +kernel)

private theorem cover7393_2336 : every (D7393.tileCover) 2336=true :=
  block_extend (D7393.tileCover) 2304 32 cover7393_2304 (by decide +kernel)

private theorem cover7393_2368 : every (D7393.tileCover) 2368=true :=
  block_extend (D7393.tileCover) 2336 32 cover7393_2336 (by decide +kernel)

private theorem cover7393_2400 : every (D7393.tileCover) 2400=true :=
  block_extend (D7393.tileCover) 2368 32 cover7393_2368 (by decide +kernel)

private theorem cover7393_2432 : every (D7393.tileCover) 2432=true :=
  block_extend (D7393.tileCover) 2400 32 cover7393_2400 (by decide +kernel)

private theorem cover7393_2464 : every (D7393.tileCover) 2464=true :=
  block_extend (D7393.tileCover) 2432 32 cover7393_2432 (by decide +kernel)

private theorem cover7393_2496 : every (D7393.tileCover) 2496=true :=
  block_extend (D7393.tileCover) 2464 32 cover7393_2464 (by decide +kernel)

private theorem cover7393_2528 : every (D7393.tileCover) 2528=true :=
  block_extend (D7393.tileCover) 2496 32 cover7393_2496 (by decide +kernel)

private theorem cover7393_2560 : every (D7393.tileCover) 2560=true :=
  block_extend (D7393.tileCover) 2528 32 cover7393_2528 (by decide +kernel)

private theorem cover7393_2592 : every (D7393.tileCover) 2592=true :=
  block_extend (D7393.tileCover) 2560 32 cover7393_2560 (by decide +kernel)

private theorem cover7393_2624 : every (D7393.tileCover) 2624=true :=
  block_extend (D7393.tileCover) 2592 32 cover7393_2592 (by decide +kernel)

private theorem cover7393_2656 : every (D7393.tileCover) 2656=true :=
  block_extend (D7393.tileCover) 2624 32 cover7393_2624 (by decide +kernel)

private theorem cover7393_2688 : every (D7393.tileCover) 2688=true :=
  block_extend (D7393.tileCover) 2656 32 cover7393_2656 (by decide +kernel)

private theorem cover7393_2720 : every (D7393.tileCover) 2720=true :=
  block_extend (D7393.tileCover) 2688 32 cover7393_2688 (by decide +kernel)

private theorem cover7393_2752 : every (D7393.tileCover) 2752=true :=
  block_extend (D7393.tileCover) 2720 32 cover7393_2720 (by decide +kernel)

private theorem cover7393_2784 : every (D7393.tileCover) 2784=true :=
  block_extend (D7393.tileCover) 2752 32 cover7393_2752 (by decide +kernel)

private theorem cover7393_2816 : every (D7393.tileCover) 2816=true :=
  block_extend (D7393.tileCover) 2784 32 cover7393_2784 (by decide +kernel)

private theorem cover7393_2848 : every (D7393.tileCover) 2848=true :=
  block_extend (D7393.tileCover) 2816 32 cover7393_2816 (by decide +kernel)

private theorem cover7393_2880 : every (D7393.tileCover) 2880=true :=
  block_extend (D7393.tileCover) 2848 32 cover7393_2848 (by decide +kernel)

private theorem cover7393_2912 : every (D7393.tileCover) 2912=true :=
  block_extend (D7393.tileCover) 2880 32 cover7393_2880 (by decide +kernel)

private theorem cover7393_2944 : every (D7393.tileCover) 2944=true :=
  block_extend (D7393.tileCover) 2912 32 cover7393_2912 (by decide +kernel)

private theorem cover7393_2976 : every (D7393.tileCover) 2976=true :=
  block_extend (D7393.tileCover) 2944 32 cover7393_2944 (by decide +kernel)

private theorem cover7393_3008 : every (D7393.tileCover) 3008=true :=
  block_extend (D7393.tileCover) 2976 32 cover7393_2976 (by decide +kernel)

private theorem cover7393_3040 : every (D7393.tileCover) 3040=true :=
  block_extend (D7393.tileCover) 3008 32 cover7393_3008 (by decide +kernel)

private theorem cover7393_3072 : every (D7393.tileCover) 3072=true :=
  block_extend (D7393.tileCover) 3040 32 cover7393_3040 (by decide +kernel)

private theorem cover7393_3104 : every (D7393.tileCover) 3104=true :=
  block_extend (D7393.tileCover) 3072 32 cover7393_3072 (by decide +kernel)

private theorem cover7393_3136 : every (D7393.tileCover) 3136=true :=
  block_extend (D7393.tileCover) 3104 32 cover7393_3104 (by decide +kernel)

private theorem cover7393_3168 : every (D7393.tileCover) 3168=true :=
  block_extend (D7393.tileCover) 3136 32 cover7393_3136 (by decide +kernel)

private theorem cover7393_3200 : every (D7393.tileCover) 3200=true :=
  block_extend (D7393.tileCover) 3168 32 cover7393_3168 (by decide +kernel)

private theorem cover7393_3232 : every (D7393.tileCover) 3232=true :=
  block_extend (D7393.tileCover) 3200 32 cover7393_3200 (by decide +kernel)

private theorem cover7393_3264 : every (D7393.tileCover) 3264=true :=
  block_extend (D7393.tileCover) 3232 32 cover7393_3232 (by decide +kernel)

private theorem cover7393_3296 : every (D7393.tileCover) 3296=true :=
  block_extend (D7393.tileCover) 3264 32 cover7393_3264 (by decide +kernel)

private theorem cover7393_3328 : every (D7393.tileCover) 3328=true :=
  block_extend (D7393.tileCover) 3296 32 cover7393_3296 (by decide +kernel)

private theorem cover7393_3360 : every (D7393.tileCover) 3360=true :=
  block_extend (D7393.tileCover) 3328 32 cover7393_3328 (by decide +kernel)

private theorem cover7393_3392 : every (D7393.tileCover) 3392=true :=
  block_extend (D7393.tileCover) 3360 32 cover7393_3360 (by decide +kernel)

private theorem cover7393_3424 : every (D7393.tileCover) 3424=true :=
  block_extend (D7393.tileCover) 3392 32 cover7393_3392 (by decide +kernel)

private theorem cover7393_3456 : every (D7393.tileCover) 3456=true :=
  block_extend (D7393.tileCover) 3424 32 cover7393_3424 (by decide +kernel)

private theorem cover7393_3488 : every (D7393.tileCover) 3488=true :=
  block_extend (D7393.tileCover) 3456 32 cover7393_3456 (by decide +kernel)

private theorem cover7393_3520 : every (D7393.tileCover) 3520=true :=
  block_extend (D7393.tileCover) 3488 32 cover7393_3488 (by decide +kernel)

private theorem cover7393_3552 : every (D7393.tileCover) 3552=true :=
  block_extend (D7393.tileCover) 3520 32 cover7393_3520 (by decide +kernel)

private theorem cover7393_3584 : every (D7393.tileCover) 3584=true :=
  block_extend (D7393.tileCover) 3552 32 cover7393_3552 (by decide +kernel)

private theorem cover7393_3616 : every (D7393.tileCover) 3616=true :=
  block_extend (D7393.tileCover) 3584 32 cover7393_3584 (by decide +kernel)

private theorem cover7393_3648 : every (D7393.tileCover) 3648=true :=
  block_extend (D7393.tileCover) 3616 32 cover7393_3616 (by decide +kernel)

private theorem cover7393_3680 : every (D7393.tileCover) 3680=true :=
  block_extend (D7393.tileCover) 3648 32 cover7393_3648 (by decide +kernel)

private theorem cover7393_3712 : every (D7393.tileCover) 3712=true :=
  block_extend (D7393.tileCover) 3680 32 cover7393_3680 (by decide +kernel)

private theorem cover7393_3744 : every (D7393.tileCover) 3744=true :=
  block_extend (D7393.tileCover) 3712 32 cover7393_3712 (by decide +kernel)

private theorem cover7393_3776 : every (D7393.tileCover) 3776=true :=
  block_extend (D7393.tileCover) 3744 32 cover7393_3744 (by decide +kernel)

private theorem cover7393_3808 : every (D7393.tileCover) 3808=true :=
  block_extend (D7393.tileCover) 3776 32 cover7393_3776 (by decide +kernel)

private theorem cover7393_3840 : every (D7393.tileCover) 3840=true :=
  block_extend (D7393.tileCover) 3808 32 cover7393_3808 (by decide +kernel)

private theorem cover7393_3872 : every (D7393.tileCover) 3872=true :=
  block_extend (D7393.tileCover) 3840 32 cover7393_3840 (by decide +kernel)

private theorem cover7393_3904 : every (D7393.tileCover) 3904=true :=
  block_extend (D7393.tileCover) 3872 32 cover7393_3872 (by decide +kernel)

private theorem cover7393_3936 : every (D7393.tileCover) 3936=true :=
  block_extend (D7393.tileCover) 3904 32 cover7393_3904 (by decide +kernel)

private theorem cover7393_3968 : every (D7393.tileCover) 3968=true :=
  block_extend (D7393.tileCover) 3936 32 cover7393_3936 (by decide +kernel)

private theorem cover7393_4000 : every (D7393.tileCover) 4000=true :=
  block_extend (D7393.tileCover) 3968 32 cover7393_3968 (by decide +kernel)

private theorem cover7393_4032 : every (D7393.tileCover) 4032=true :=
  block_extend (D7393.tileCover) 4000 32 cover7393_4000 (by decide +kernel)

private theorem cover7393_4064 : every (D7393.tileCover) 4064=true :=
  block_extend (D7393.tileCover) 4032 32 cover7393_4032 (by decide +kernel)

private theorem cover7393_4096 : every (D7393.tileCover) 4096=true :=
  block_extend (D7393.tileCover) 4064 32 cover7393_4064 (by decide +kernel)

private theorem cover7393_4128 : every (D7393.tileCover) 4128=true :=
  block_extend (D7393.tileCover) 4096 32 cover7393_4096 (by decide +kernel)

private theorem cover7393_4160 : every (D7393.tileCover) 4160=true :=
  block_extend (D7393.tileCover) 4128 32 cover7393_4128 (by decide +kernel)

private theorem cover7393_4192 : every (D7393.tileCover) 4192=true :=
  block_extend (D7393.tileCover) 4160 32 cover7393_4160 (by decide +kernel)

private theorem cover7393_4224 : every (D7393.tileCover) 4224=true :=
  block_extend (D7393.tileCover) 4192 32 cover7393_4192 (by decide +kernel)

private theorem cover7393_4256 : every (D7393.tileCover) 4256=true :=
  block_extend (D7393.tileCover) 4224 32 cover7393_4224 (by decide +kernel)

private theorem cover7393_4288 : every (D7393.tileCover) 4288=true :=
  block_extend (D7393.tileCover) 4256 32 cover7393_4256 (by decide +kernel)

private theorem cover7393_4320 : every (D7393.tileCover) 4320=true :=
  block_extend (D7393.tileCover) 4288 32 cover7393_4288 (by decide +kernel)

private theorem cover7393_4352 : every (D7393.tileCover) 4352=true :=
  block_extend (D7393.tileCover) 4320 32 cover7393_4320 (by decide +kernel)

private theorem cover7393_4384 : every (D7393.tileCover) 4384=true :=
  block_extend (D7393.tileCover) 4352 32 cover7393_4352 (by decide +kernel)

private theorem cover7393_4416 : every (D7393.tileCover) 4416=true :=
  block_extend (D7393.tileCover) 4384 32 cover7393_4384 (by decide +kernel)

private theorem cover7393_4448 : every (D7393.tileCover) 4448=true :=
  block_extend (D7393.tileCover) 4416 32 cover7393_4416 (by decide +kernel)

private theorem cover7393_4480 : every (D7393.tileCover) 4480=true :=
  block_extend (D7393.tileCover) 4448 32 cover7393_4448 (by decide +kernel)

private theorem cover7393_4512 : every (D7393.tileCover) 4512=true :=
  block_extend (D7393.tileCover) 4480 32 cover7393_4480 (by decide +kernel)

private theorem cover7393_4544 : every (D7393.tileCover) 4544=true :=
  block_extend (D7393.tileCover) 4512 32 cover7393_4512 (by decide +kernel)

private theorem cover7393_4576 : every (D7393.tileCover) 4576=true :=
  block_extend (D7393.tileCover) 4544 32 cover7393_4544 (by decide +kernel)

private theorem cover7393_4608 : every (D7393.tileCover) 4608=true :=
  block_extend (D7393.tileCover) 4576 32 cover7393_4576 (by decide +kernel)

private theorem cover7393_4640 : every (D7393.tileCover) 4640=true :=
  block_extend (D7393.tileCover) 4608 32 cover7393_4608 (by decide +kernel)

private theorem cover7393_4672 : every (D7393.tileCover) 4672=true :=
  block_extend (D7393.tileCover) 4640 32 cover7393_4640 (by decide +kernel)

private theorem cover7393_4704 : every (D7393.tileCover) 4704=true :=
  block_extend (D7393.tileCover) 4672 32 cover7393_4672 (by decide +kernel)

private theorem cover7393_4736 : every (D7393.tileCover) 4736=true :=
  block_extend (D7393.tileCover) 4704 32 cover7393_4704 (by decide +kernel)

private theorem cover7393_4768 : every (D7393.tileCover) 4768=true :=
  block_extend (D7393.tileCover) 4736 32 cover7393_4736 (by decide +kernel)

private theorem cover7393_4800 : every (D7393.tileCover) 4800=true :=
  block_extend (D7393.tileCover) 4768 32 cover7393_4768 (by decide +kernel)

private theorem cover7393_4832 : every (D7393.tileCover) 4832=true :=
  block_extend (D7393.tileCover) 4800 32 cover7393_4800 (by decide +kernel)

private theorem cover7393_4864 : every (D7393.tileCover) 4864=true :=
  block_extend (D7393.tileCover) 4832 32 cover7393_4832 (by decide +kernel)

private theorem cover7393_4896 : every (D7393.tileCover) 4896=true :=
  block_extend (D7393.tileCover) 4864 32 cover7393_4864 (by decide +kernel)

private theorem cover7393_4928 : every (D7393.tileCover) 4928=true :=
  block_extend (D7393.tileCover) 4896 32 cover7393_4896 (by decide +kernel)

private theorem cover7393_4960 : every (D7393.tileCover) 4960=true :=
  block_extend (D7393.tileCover) 4928 32 cover7393_4928 (by decide +kernel)

private theorem cover7393_4992 : every (D7393.tileCover) 4992=true :=
  block_extend (D7393.tileCover) 4960 32 cover7393_4960 (by decide +kernel)

private theorem cover7393_5024 : every (D7393.tileCover) 5024=true :=
  block_extend (D7393.tileCover) 4992 32 cover7393_4992 (by decide +kernel)

private theorem cover7393_5056 : every (D7393.tileCover) 5056=true :=
  block_extend (D7393.tileCover) 5024 32 cover7393_5024 (by decide +kernel)

private theorem cover7393_5088 : every (D7393.tileCover) 5088=true :=
  block_extend (D7393.tileCover) 5056 32 cover7393_5056 (by decide +kernel)

private theorem cover7393_5120 : every (D7393.tileCover) 5120=true :=
  block_extend (D7393.tileCover) 5088 32 cover7393_5088 (by decide +kernel)

private theorem cover7393_5152 : every (D7393.tileCover) 5152=true :=
  block_extend (D7393.tileCover) 5120 32 cover7393_5120 (by decide +kernel)

private theorem cover7393_5184 : every (D7393.tileCover) 5184=true :=
  block_extend (D7393.tileCover) 5152 32 cover7393_5152 (by decide +kernel)

private theorem cover7393_5216 : every (D7393.tileCover) 5216=true :=
  block_extend (D7393.tileCover) 5184 32 cover7393_5184 (by decide +kernel)

private theorem cover7393_5248 : every (D7393.tileCover) 5248=true :=
  block_extend (D7393.tileCover) 5216 32 cover7393_5216 (by decide +kernel)

private theorem cover7393_5280 : every (D7393.tileCover) 5280=true :=
  block_extend (D7393.tileCover) 5248 32 cover7393_5248 (by decide +kernel)

private theorem cover7393_5312 : every (D7393.tileCover) 5312=true :=
  block_extend (D7393.tileCover) 5280 32 cover7393_5280 (by decide +kernel)

private theorem cover7393_5344 : every (D7393.tileCover) 5344=true :=
  block_extend (D7393.tileCover) 5312 32 cover7393_5312 (by decide +kernel)

private theorem cover7393_5376 : every (D7393.tileCover) 5376=true :=
  block_extend (D7393.tileCover) 5344 32 cover7393_5344 (by decide +kernel)

private theorem cover7393_5408 : every (D7393.tileCover) 5408=true :=
  block_extend (D7393.tileCover) 5376 32 cover7393_5376 (by decide +kernel)

private theorem cover7393_5440 : every (D7393.tileCover) 5440=true :=
  block_extend (D7393.tileCover) 5408 32 cover7393_5408 (by decide +kernel)

private theorem cover7393_5472 : every (D7393.tileCover) 5472=true :=
  block_extend (D7393.tileCover) 5440 32 cover7393_5440 (by decide +kernel)

private theorem cover7393_5504 : every (D7393.tileCover) 5504=true :=
  block_extend (D7393.tileCover) 5472 32 cover7393_5472 (by decide +kernel)

private theorem cover7393_5536 : every (D7393.tileCover) 5536=true :=
  block_extend (D7393.tileCover) 5504 32 cover7393_5504 (by decide +kernel)

private theorem cover7393_5568 : every (D7393.tileCover) 5568=true :=
  block_extend (D7393.tileCover) 5536 32 cover7393_5536 (by decide +kernel)

private theorem cover7393_5600 : every (D7393.tileCover) 5600=true :=
  block_extend (D7393.tileCover) 5568 32 cover7393_5568 (by decide +kernel)

private theorem cover7393_5632 : every (D7393.tileCover) 5632=true :=
  block_extend (D7393.tileCover) 5600 32 cover7393_5600 (by decide +kernel)

private theorem cover7393_5664 : every (D7393.tileCover) 5664=true :=
  block_extend (D7393.tileCover) 5632 32 cover7393_5632 (by decide +kernel)

private theorem cover7393_5696 : every (D7393.tileCover) 5696=true :=
  block_extend (D7393.tileCover) 5664 32 cover7393_5664 (by decide +kernel)

private theorem cover7393_5728 : every (D7393.tileCover) 5728=true :=
  block_extend (D7393.tileCover) 5696 32 cover7393_5696 (by decide +kernel)

private theorem cover7393_5760 : every (D7393.tileCover) 5760=true :=
  block_extend (D7393.tileCover) 5728 32 cover7393_5728 (by decide +kernel)

private theorem cover7393_5792 : every (D7393.tileCover) 5792=true :=
  block_extend (D7393.tileCover) 5760 32 cover7393_5760 (by decide +kernel)

private theorem cover7393_5824 : every (D7393.tileCover) 5824=true :=
  block_extend (D7393.tileCover) 5792 32 cover7393_5792 (by decide +kernel)

private theorem cover7393_5856 : every (D7393.tileCover) 5856=true :=
  block_extend (D7393.tileCover) 5824 32 cover7393_5824 (by decide +kernel)

private theorem cover7393_5888 : every (D7393.tileCover) 5888=true :=
  block_extend (D7393.tileCover) 5856 32 cover7393_5856 (by decide +kernel)

private theorem cover7393_5920 : every (D7393.tileCover) 5920=true :=
  block_extend (D7393.tileCover) 5888 32 cover7393_5888 (by decide +kernel)

private theorem cover7393_5952 : every (D7393.tileCover) 5952=true :=
  block_extend (D7393.tileCover) 5920 32 cover7393_5920 (by decide +kernel)

private theorem cover7393_5984 : every (D7393.tileCover) 5984=true :=
  block_extend (D7393.tileCover) 5952 32 cover7393_5952 (by decide +kernel)

private theorem cover7393_6016 : every (D7393.tileCover) 6016=true :=
  block_extend (D7393.tileCover) 5984 32 cover7393_5984 (by decide +kernel)

private theorem cover7393_6048 : every (D7393.tileCover) 6048=true :=
  block_extend (D7393.tileCover) 6016 32 cover7393_6016 (by decide +kernel)

private theorem cover7393_6080 : every (D7393.tileCover) 6080=true :=
  block_extend (D7393.tileCover) 6048 32 cover7393_6048 (by decide +kernel)

private theorem cover7393_6112 : every (D7393.tileCover) 6112=true :=
  block_extend (D7393.tileCover) 6080 32 cover7393_6080 (by decide +kernel)

private theorem cover7393_6144 : every (D7393.tileCover) 6144=true :=
  block_extend (D7393.tileCover) 6112 32 cover7393_6112 (by decide +kernel)

private theorem cover7393_6176 : every (D7393.tileCover) 6176=true :=
  block_extend (D7393.tileCover) 6144 32 cover7393_6144 (by decide +kernel)

private theorem cover7393_6208 : every (D7393.tileCover) 6208=true :=
  block_extend (D7393.tileCover) 6176 32 cover7393_6176 (by decide +kernel)

private theorem cover7393_6240 : every (D7393.tileCover) 6240=true :=
  block_extend (D7393.tileCover) 6208 32 cover7393_6208 (by decide +kernel)

private theorem cover7393_6272 : every (D7393.tileCover) 6272=true :=
  block_extend (D7393.tileCover) 6240 32 cover7393_6240 (by decide +kernel)

private theorem cover7393_6304 : every (D7393.tileCover) 6304=true :=
  block_extend (D7393.tileCover) 6272 32 cover7393_6272 (by decide +kernel)

private theorem cover7393_6336 : every (D7393.tileCover) 6336=true :=
  block_extend (D7393.tileCover) 6304 32 cover7393_6304 (by decide +kernel)

private theorem cover7393_6368 : every (D7393.tileCover) 6368=true :=
  block_extend (D7393.tileCover) 6336 32 cover7393_6336 (by decide +kernel)

private theorem cover7393_6400 : every (D7393.tileCover) 6400=true :=
  block_extend (D7393.tileCover) 6368 32 cover7393_6368 (by decide +kernel)

private theorem cover7393_6432 : every (D7393.tileCover) 6432=true :=
  block_extend (D7393.tileCover) 6400 32 cover7393_6400 (by decide +kernel)

private theorem cover7393_6464 : every (D7393.tileCover) 6464=true :=
  block_extend (D7393.tileCover) 6432 32 cover7393_6432 (by decide +kernel)

private theorem cover7393_6496 : every (D7393.tileCover) 6496=true :=
  block_extend (D7393.tileCover) 6464 32 cover7393_6464 (by decide +kernel)

private theorem cover7393_6528 : every (D7393.tileCover) 6528=true :=
  block_extend (D7393.tileCover) 6496 32 cover7393_6496 (by decide +kernel)

private theorem cover7393_6560 : every (D7393.tileCover) 6560=true :=
  block_extend (D7393.tileCover) 6528 32 cover7393_6528 (by decide +kernel)

private theorem cover7393_6592 : every (D7393.tileCover) 6592=true :=
  block_extend (D7393.tileCover) 6560 32 cover7393_6560 (by decide +kernel)

private theorem cover7393_6624 : every (D7393.tileCover) 6624=true :=
  block_extend (D7393.tileCover) 6592 32 cover7393_6592 (by decide +kernel)

private theorem cover7393_6656 : every (D7393.tileCover) 6656=true :=
  block_extend (D7393.tileCover) 6624 32 cover7393_6624 (by decide +kernel)

private theorem cover7393_6688 : every (D7393.tileCover) 6688=true :=
  block_extend (D7393.tileCover) 6656 32 cover7393_6656 (by decide +kernel)

private theorem cover7393_6720 : every (D7393.tileCover) 6720=true :=
  block_extend (D7393.tileCover) 6688 32 cover7393_6688 (by decide +kernel)

private theorem cover7393_6752 : every (D7393.tileCover) 6752=true :=
  block_extend (D7393.tileCover) 6720 32 cover7393_6720 (by decide +kernel)

private theorem cover7393_6784 : every (D7393.tileCover) 6784=true :=
  block_extend (D7393.tileCover) 6752 32 cover7393_6752 (by decide +kernel)

private theorem cover7393_6816 : every (D7393.tileCover) 6816=true :=
  block_extend (D7393.tileCover) 6784 32 cover7393_6784 (by decide +kernel)

private theorem cover7393_6848 : every (D7393.tileCover) 6848=true :=
  block_extend (D7393.tileCover) 6816 32 cover7393_6816 (by decide +kernel)

private theorem cover7393_6880 : every (D7393.tileCover) 6880=true :=
  block_extend (D7393.tileCover) 6848 32 cover7393_6848 (by decide +kernel)

private theorem cover7393_6912 : every (D7393.tileCover) 6912=true :=
  block_extend (D7393.tileCover) 6880 32 cover7393_6880 (by decide +kernel)

private theorem cover7393_6944 : every (D7393.tileCover) 6944=true :=
  block_extend (D7393.tileCover) 6912 32 cover7393_6912 (by decide +kernel)

private theorem cover7393_6976 : every (D7393.tileCover) 6976=true :=
  block_extend (D7393.tileCover) 6944 32 cover7393_6944 (by decide +kernel)

private theorem cover7393_7008 : every (D7393.tileCover) 7008=true :=
  block_extend (D7393.tileCover) 6976 32 cover7393_6976 (by decide +kernel)

private theorem cover7393_7040 : every (D7393.tileCover) 7040=true :=
  block_extend (D7393.tileCover) 7008 32 cover7393_7008 (by decide +kernel)

private theorem cover7393_7072 : every (D7393.tileCover) 7072=true :=
  block_extend (D7393.tileCover) 7040 32 cover7393_7040 (by decide +kernel)

private theorem cover7393_7104 : every (D7393.tileCover) 7104=true :=
  block_extend (D7393.tileCover) 7072 32 cover7393_7072 (by decide +kernel)

private theorem cover7393_7136 : every (D7393.tileCover) 7136=true :=
  block_extend (D7393.tileCover) 7104 32 cover7393_7104 (by decide +kernel)

private theorem cover7393_7168 : every (D7393.tileCover) 7168=true :=
  block_extend (D7393.tileCover) 7136 32 cover7393_7136 (by decide +kernel)

private theorem cover7393_7200 : every (D7393.tileCover) 7200=true :=
  block_extend (D7393.tileCover) 7168 32 cover7393_7168 (by decide +kernel)

private theorem cover7393_7232 : every (D7393.tileCover) 7232=true :=
  block_extend (D7393.tileCover) 7200 32 cover7393_7200 (by decide +kernel)

private theorem cover7393_7264 : every (D7393.tileCover) 7264=true :=
  block_extend (D7393.tileCover) 7232 32 cover7393_7232 (by decide +kernel)

private theorem cover7393_7296 : every (D7393.tileCover) 7296=true :=
  block_extend (D7393.tileCover) 7264 32 cover7393_7264 (by decide +kernel)

private theorem cover7393_7328 : every (D7393.tileCover) 7328=true :=
  block_extend (D7393.tileCover) 7296 32 cover7393_7296 (by decide +kernel)

private theorem cover7393_7360 : every (D7393.tileCover) 7360=true :=
  block_extend (D7393.tileCover) 7328 32 cover7393_7328 (by decide +kernel)

private theorem cover7393_7392 : every (D7393.tileCover) 7392=true :=
  block_extend (D7393.tileCover) 7360 32 cover7393_7360 (by decide +kernel)

theorem cover7393 : every (D7393.tileCover) 7393=true :=
  block_extend (D7393.tileCover) 7392 1 cover7393_7392 (by decide +kernel)

#print axioms cover7393


end OMA.SemiMagicCubes.Scale133Local.High
