import Scale133GenusTwoLocal3517Data

namespace OMA.SemiMagicCubes.Scale133Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked3517_squareTest_192 : every sieve3517.squareTest 192=true :=
  every_extend sieve3517.squareTest 0 192 (by rfl) (by decide +kernel)

private theorem checked3517_squareTest_384 : every sieve3517.squareTest 384=true :=
  every_extend sieve3517.squareTest 192 192 checked3517_squareTest_192 (by decide +kernel)

private theorem checked3517_squareTest_576 : every sieve3517.squareTest 576=true :=
  every_extend sieve3517.squareTest 384 192 checked3517_squareTest_384 (by decide +kernel)

private theorem checked3517_squareTest_768 : every sieve3517.squareTest 768=true :=
  every_extend sieve3517.squareTest 576 192 checked3517_squareTest_576 (by decide +kernel)

private theorem checked3517_squareTest_960 : every sieve3517.squareTest 960=true :=
  every_extend sieve3517.squareTest 768 192 checked3517_squareTest_768 (by decide +kernel)

private theorem checked3517_squareTest_1152 : every sieve3517.squareTest 1152=true :=
  every_extend sieve3517.squareTest 960 192 checked3517_squareTest_960 (by decide +kernel)

private theorem checked3517_squareTest_1344 : every sieve3517.squareTest 1344=true :=
  every_extend sieve3517.squareTest 1152 192 checked3517_squareTest_1152 (by decide +kernel)

private theorem checked3517_squareTest_1536 : every sieve3517.squareTest 1536=true :=
  every_extend sieve3517.squareTest 1344 192 checked3517_squareTest_1344 (by decide +kernel)

private theorem checked3517_squareTest_1728 : every sieve3517.squareTest 1728=true :=
  every_extend sieve3517.squareTest 1536 192 checked3517_squareTest_1536 (by decide +kernel)

private theorem checked3517_squareTest_1920 : every sieve3517.squareTest 1920=true :=
  every_extend sieve3517.squareTest 1728 192 checked3517_squareTest_1728 (by decide +kernel)

private theorem checked3517_squareTest_2112 : every sieve3517.squareTest 2112=true :=
  every_extend sieve3517.squareTest 1920 192 checked3517_squareTest_1920 (by decide +kernel)

private theorem checked3517_squareTest_2304 : every sieve3517.squareTest 2304=true :=
  every_extend sieve3517.squareTest 2112 192 checked3517_squareTest_2112 (by decide +kernel)

private theorem checked3517_squareTest_2496 : every sieve3517.squareTest 2496=true :=
  every_extend sieve3517.squareTest 2304 192 checked3517_squareTest_2304 (by decide +kernel)

private theorem checked3517_squareTest_2688 : every sieve3517.squareTest 2688=true :=
  every_extend sieve3517.squareTest 2496 192 checked3517_squareTest_2496 (by decide +kernel)

private theorem checked3517_squareTest_2880 : every sieve3517.squareTest 2880=true :=
  every_extend sieve3517.squareTest 2688 192 checked3517_squareTest_2688 (by decide +kernel)

private theorem checked3517_squareTest_3072 : every sieve3517.squareTest 3072=true :=
  every_extend sieve3517.squareTest 2880 192 checked3517_squareTest_2880 (by decide +kernel)

private theorem checked3517_squareTest_3264 : every sieve3517.squareTest 3264=true :=
  every_extend sieve3517.squareTest 3072 192 checked3517_squareTest_3072 (by decide +kernel)

private theorem checked3517_squareTest_3456 : every sieve3517.squareTest 3456=true :=
  every_extend sieve3517.squareTest 3264 192 checked3517_squareTest_3264 (by decide +kernel)

theorem checked3517_squareTest_3517 : every sieve3517.squareTest 3517=true :=
  every_extend sieve3517.squareTest 3456 61 checked3517_squareTest_3456 (by decide +kernel)

#print axioms checked3517_squareTest_3517

private theorem checked3517_coverTest_192 : every sieve3517.coverTest 192=true :=
  every_extend sieve3517.coverTest 0 192 (by rfl) (by decide +kernel)

private theorem checked3517_coverTest_384 : every sieve3517.coverTest 384=true :=
  every_extend sieve3517.coverTest 192 192 checked3517_coverTest_192 (by decide +kernel)

private theorem checked3517_coverTest_576 : every sieve3517.coverTest 576=true :=
  every_extend sieve3517.coverTest 384 192 checked3517_coverTest_384 (by decide +kernel)

private theorem checked3517_coverTest_768 : every sieve3517.coverTest 768=true :=
  every_extend sieve3517.coverTest 576 192 checked3517_coverTest_576 (by decide +kernel)

private theorem checked3517_coverTest_960 : every sieve3517.coverTest 960=true :=
  every_extend sieve3517.coverTest 768 192 checked3517_coverTest_768 (by decide +kernel)

private theorem checked3517_coverTest_1152 : every sieve3517.coverTest 1152=true :=
  every_extend sieve3517.coverTest 960 192 checked3517_coverTest_960 (by decide +kernel)

private theorem checked3517_coverTest_1344 : every sieve3517.coverTest 1344=true :=
  every_extend sieve3517.coverTest 1152 192 checked3517_coverTest_1152 (by decide +kernel)

private theorem checked3517_coverTest_1536 : every sieve3517.coverTest 1536=true :=
  every_extend sieve3517.coverTest 1344 192 checked3517_coverTest_1344 (by decide +kernel)

private theorem checked3517_coverTest_1728 : every sieve3517.coverTest 1728=true :=
  every_extend sieve3517.coverTest 1536 192 checked3517_coverTest_1536 (by decide +kernel)

private theorem checked3517_coverTest_1920 : every sieve3517.coverTest 1920=true :=
  every_extend sieve3517.coverTest 1728 192 checked3517_coverTest_1728 (by decide +kernel)

private theorem checked3517_coverTest_2112 : every sieve3517.coverTest 2112=true :=
  every_extend sieve3517.coverTest 1920 192 checked3517_coverTest_1920 (by decide +kernel)

private theorem checked3517_coverTest_2304 : every sieve3517.coverTest 2304=true :=
  every_extend sieve3517.coverTest 2112 192 checked3517_coverTest_2112 (by decide +kernel)

private theorem checked3517_coverTest_2496 : every sieve3517.coverTest 2496=true :=
  every_extend sieve3517.coverTest 2304 192 checked3517_coverTest_2304 (by decide +kernel)

private theorem checked3517_coverTest_2688 : every sieve3517.coverTest 2688=true :=
  every_extend sieve3517.coverTest 2496 192 checked3517_coverTest_2496 (by decide +kernel)

private theorem checked3517_coverTest_2880 : every sieve3517.coverTest 2880=true :=
  every_extend sieve3517.coverTest 2688 192 checked3517_coverTest_2688 (by decide +kernel)

private theorem checked3517_coverTest_3072 : every sieve3517.coverTest 3072=true :=
  every_extend sieve3517.coverTest 2880 192 checked3517_coverTest_2880 (by decide +kernel)

private theorem checked3517_coverTest_3264 : every sieve3517.coverTest 3264=true :=
  every_extend sieve3517.coverTest 3072 192 checked3517_coverTest_3072 (by decide +kernel)

private theorem checked3517_coverTest_3456 : every sieve3517.coverTest 3456=true :=
  every_extend sieve3517.coverTest 3264 192 checked3517_coverTest_3264 (by decide +kernel)

theorem checked3517_coverTest_3517 : every sieve3517.coverTest 3517=true :=
  every_extend sieve3517.coverTest 3456 61 checked3517_coverTest_3456 (by decide +kernel)

#print axioms checked3517_coverTest_3517


end OMA.SemiMagicCubes.Scale133Local
