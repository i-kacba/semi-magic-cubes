import Scale133GenusTwoLocal3517Data

namespace OMA.SemiMagicCubes.Scale133Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked3517_cubeTest_192 : every sieve3517.cubeTest 192=true :=
  every_extend sieve3517.cubeTest 0 192 (by rfl) (by decide +kernel)

private theorem checked3517_cubeTest_384 : every sieve3517.cubeTest 384=true :=
  every_extend sieve3517.cubeTest 192 192 checked3517_cubeTest_192 (by decide +kernel)

private theorem checked3517_cubeTest_576 : every sieve3517.cubeTest 576=true :=
  every_extend sieve3517.cubeTest 384 192 checked3517_cubeTest_384 (by decide +kernel)

private theorem checked3517_cubeTest_768 : every sieve3517.cubeTest 768=true :=
  every_extend sieve3517.cubeTest 576 192 checked3517_cubeTest_576 (by decide +kernel)

private theorem checked3517_cubeTest_960 : every sieve3517.cubeTest 960=true :=
  every_extend sieve3517.cubeTest 768 192 checked3517_cubeTest_768 (by decide +kernel)

private theorem checked3517_cubeTest_1152 : every sieve3517.cubeTest 1152=true :=
  every_extend sieve3517.cubeTest 960 192 checked3517_cubeTest_960 (by decide +kernel)

private theorem checked3517_cubeTest_1344 : every sieve3517.cubeTest 1344=true :=
  every_extend sieve3517.cubeTest 1152 192 checked3517_cubeTest_1152 (by decide +kernel)

private theorem checked3517_cubeTest_1536 : every sieve3517.cubeTest 1536=true :=
  every_extend sieve3517.cubeTest 1344 192 checked3517_cubeTest_1344 (by decide +kernel)

private theorem checked3517_cubeTest_1728 : every sieve3517.cubeTest 1728=true :=
  every_extend sieve3517.cubeTest 1536 192 checked3517_cubeTest_1536 (by decide +kernel)

private theorem checked3517_cubeTest_1920 : every sieve3517.cubeTest 1920=true :=
  every_extend sieve3517.cubeTest 1728 192 checked3517_cubeTest_1728 (by decide +kernel)

private theorem checked3517_cubeTest_2112 : every sieve3517.cubeTest 2112=true :=
  every_extend sieve3517.cubeTest 1920 192 checked3517_cubeTest_1920 (by decide +kernel)

private theorem checked3517_cubeTest_2304 : every sieve3517.cubeTest 2304=true :=
  every_extend sieve3517.cubeTest 2112 192 checked3517_cubeTest_2112 (by decide +kernel)

private theorem checked3517_cubeTest_2496 : every sieve3517.cubeTest 2496=true :=
  every_extend sieve3517.cubeTest 2304 192 checked3517_cubeTest_2304 (by decide +kernel)

private theorem checked3517_cubeTest_2688 : every sieve3517.cubeTest 2688=true :=
  every_extend sieve3517.cubeTest 2496 192 checked3517_cubeTest_2496 (by decide +kernel)

private theorem checked3517_cubeTest_2880 : every sieve3517.cubeTest 2880=true :=
  every_extend sieve3517.cubeTest 2688 192 checked3517_cubeTest_2688 (by decide +kernel)

private theorem checked3517_cubeTest_3072 : every sieve3517.cubeTest 3072=true :=
  every_extend sieve3517.cubeTest 2880 192 checked3517_cubeTest_2880 (by decide +kernel)

private theorem checked3517_cubeTest_3264 : every sieve3517.cubeTest 3264=true :=
  every_extend sieve3517.cubeTest 3072 192 checked3517_cubeTest_3072 (by decide +kernel)

private theorem checked3517_cubeTest_3456 : every sieve3517.cubeTest 3456=true :=
  every_extend sieve3517.cubeTest 3264 192 checked3517_cubeTest_3264 (by decide +kernel)

theorem checked3517_cubeTest_3517 : every sieve3517.cubeTest 3517=true :=
  every_extend sieve3517.cubeTest 3456 61 checked3517_cubeTest_3456 (by decide +kernel)

#print axioms checked3517_cubeTest_3517

private theorem checked3517_rowTest_192 : every sieve3517.rowTest 192=true :=
  every_extend sieve3517.rowTest 0 192 (by rfl) (by decide +kernel)

private theorem checked3517_rowTest_384 : every sieve3517.rowTest 384=true :=
  every_extend sieve3517.rowTest 192 192 checked3517_rowTest_192 (by decide +kernel)

private theorem checked3517_rowTest_576 : every sieve3517.rowTest 576=true :=
  every_extend sieve3517.rowTest 384 192 checked3517_rowTest_384 (by decide +kernel)

private theorem checked3517_rowTest_768 : every sieve3517.rowTest 768=true :=
  every_extend sieve3517.rowTest 576 192 checked3517_rowTest_576 (by decide +kernel)

private theorem checked3517_rowTest_960 : every sieve3517.rowTest 960=true :=
  every_extend sieve3517.rowTest 768 192 checked3517_rowTest_768 (by decide +kernel)

private theorem checked3517_rowTest_1152 : every sieve3517.rowTest 1152=true :=
  every_extend sieve3517.rowTest 960 192 checked3517_rowTest_960 (by decide +kernel)

private theorem checked3517_rowTest_1344 : every sieve3517.rowTest 1344=true :=
  every_extend sieve3517.rowTest 1152 192 checked3517_rowTest_1152 (by decide +kernel)

private theorem checked3517_rowTest_1536 : every sieve3517.rowTest 1536=true :=
  every_extend sieve3517.rowTest 1344 192 checked3517_rowTest_1344 (by decide +kernel)

private theorem checked3517_rowTest_1728 : every sieve3517.rowTest 1728=true :=
  every_extend sieve3517.rowTest 1536 192 checked3517_rowTest_1536 (by decide +kernel)

private theorem checked3517_rowTest_1920 : every sieve3517.rowTest 1920=true :=
  every_extend sieve3517.rowTest 1728 192 checked3517_rowTest_1728 (by decide +kernel)

private theorem checked3517_rowTest_2112 : every sieve3517.rowTest 2112=true :=
  every_extend sieve3517.rowTest 1920 192 checked3517_rowTest_1920 (by decide +kernel)

private theorem checked3517_rowTest_2304 : every sieve3517.rowTest 2304=true :=
  every_extend sieve3517.rowTest 2112 192 checked3517_rowTest_2112 (by decide +kernel)

private theorem checked3517_rowTest_2496 : every sieve3517.rowTest 2496=true :=
  every_extend sieve3517.rowTest 2304 192 checked3517_rowTest_2304 (by decide +kernel)

private theorem checked3517_rowTest_2688 : every sieve3517.rowTest 2688=true :=
  every_extend sieve3517.rowTest 2496 192 checked3517_rowTest_2496 (by decide +kernel)

private theorem checked3517_rowTest_2880 : every sieve3517.rowTest 2880=true :=
  every_extend sieve3517.rowTest 2688 192 checked3517_rowTest_2688 (by decide +kernel)

private theorem checked3517_rowTest_3072 : every sieve3517.rowTest 3072=true :=
  every_extend sieve3517.rowTest 2880 192 checked3517_rowTest_2880 (by decide +kernel)

private theorem checked3517_rowTest_3264 : every sieve3517.rowTest 3264=true :=
  every_extend sieve3517.rowTest 3072 192 checked3517_rowTest_3072 (by decide +kernel)

private theorem checked3517_rowTest_3456 : every sieve3517.rowTest 3456=true :=
  every_extend sieve3517.rowTest 3264 192 checked3517_rowTest_3264 (by decide +kernel)

theorem checked3517_rowTest_3517 : every sieve3517.rowTest 3517=true :=
  every_extend sieve3517.rowTest 3456 61 checked3517_rowTest_3456 (by decide +kernel)

#print axioms checked3517_rowTest_3517


end OMA.SemiMagicCubes.Scale133Local
