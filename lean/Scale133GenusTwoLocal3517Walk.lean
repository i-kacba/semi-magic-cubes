import Scale133GenusTwoLocal3517Data

namespace OMA.SemiMagicCubes.Scale133Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked3517_walkTest_192 : every sieve3517.walkTest 192=true :=
  every_extend sieve3517.walkTest 0 192 (by rfl) (by decide +kernel)

private theorem checked3517_walkTest_384 : every sieve3517.walkTest 384=true :=
  every_extend sieve3517.walkTest 192 192 checked3517_walkTest_192 (by decide +kernel)

private theorem checked3517_walkTest_576 : every sieve3517.walkTest 576=true :=
  every_extend sieve3517.walkTest 384 192 checked3517_walkTest_384 (by decide +kernel)

private theorem checked3517_walkTest_768 : every sieve3517.walkTest 768=true :=
  every_extend sieve3517.walkTest 576 192 checked3517_walkTest_576 (by decide +kernel)

private theorem checked3517_walkTest_960 : every sieve3517.walkTest 960=true :=
  every_extend sieve3517.walkTest 768 192 checked3517_walkTest_768 (by decide +kernel)

private theorem checked3517_walkTest_1152 : every sieve3517.walkTest 1152=true :=
  every_extend sieve3517.walkTest 960 192 checked3517_walkTest_960 (by decide +kernel)

private theorem checked3517_walkTest_1344 : every sieve3517.walkTest 1344=true :=
  every_extend sieve3517.walkTest 1152 192 checked3517_walkTest_1152 (by decide +kernel)

private theorem checked3517_walkTest_1536 : every sieve3517.walkTest 1536=true :=
  every_extend sieve3517.walkTest 1344 192 checked3517_walkTest_1344 (by decide +kernel)

private theorem checked3517_walkTest_1728 : every sieve3517.walkTest 1728=true :=
  every_extend sieve3517.walkTest 1536 192 checked3517_walkTest_1536 (by decide +kernel)

private theorem checked3517_walkTest_1920 : every sieve3517.walkTest 1920=true :=
  every_extend sieve3517.walkTest 1728 192 checked3517_walkTest_1728 (by decide +kernel)

private theorem checked3517_walkTest_2112 : every sieve3517.walkTest 2112=true :=
  every_extend sieve3517.walkTest 1920 192 checked3517_walkTest_1920 (by decide +kernel)

private theorem checked3517_walkTest_2304 : every sieve3517.walkTest 2304=true :=
  every_extend sieve3517.walkTest 2112 192 checked3517_walkTest_2112 (by decide +kernel)

private theorem checked3517_walkTest_2496 : every sieve3517.walkTest 2496=true :=
  every_extend sieve3517.walkTest 2304 192 checked3517_walkTest_2304 (by decide +kernel)

private theorem checked3517_walkTest_2688 : every sieve3517.walkTest 2688=true :=
  every_extend sieve3517.walkTest 2496 192 checked3517_walkTest_2496 (by decide +kernel)

private theorem checked3517_walkTest_2880 : every sieve3517.walkTest 2880=true :=
  every_extend sieve3517.walkTest 2688 192 checked3517_walkTest_2688 (by decide +kernel)

private theorem checked3517_walkTest_3072 : every sieve3517.walkTest 3072=true :=
  every_extend sieve3517.walkTest 2880 192 checked3517_walkTest_2880 (by decide +kernel)

private theorem checked3517_walkTest_3264 : every sieve3517.walkTest 3264=true :=
  every_extend sieve3517.walkTest 3072 192 checked3517_walkTest_3072 (by decide +kernel)

theorem checked3517_walkTest_3455 : every sieve3517.walkTest 3455=true :=
  every_extend sieve3517.walkTest 3264 191 checked3517_walkTest_3264 (by decide +kernel)

#print axioms checked3517_walkTest_3455


end OMA.SemiMagicCubes.Scale133Local
