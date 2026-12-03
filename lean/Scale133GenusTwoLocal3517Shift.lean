import Scale133GenusTwoLocal3517Data

namespace OMA.SemiMagicCubes.Scale133Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked3517_shiftTest_192 : every sieve3517.shiftTest 192=true :=
  every_extend sieve3517.shiftTest 0 192 (by rfl) (by decide +kernel)

private theorem checked3517_shiftTest_384 : every sieve3517.shiftTest 384=true :=
  every_extend sieve3517.shiftTest 192 192 checked3517_shiftTest_192 (by decide +kernel)

private theorem checked3517_shiftTest_576 : every sieve3517.shiftTest 576=true :=
  every_extend sieve3517.shiftTest 384 192 checked3517_shiftTest_384 (by decide +kernel)

private theorem checked3517_shiftTest_768 : every sieve3517.shiftTest 768=true :=
  every_extend sieve3517.shiftTest 576 192 checked3517_shiftTest_576 (by decide +kernel)

private theorem checked3517_shiftTest_960 : every sieve3517.shiftTest 960=true :=
  every_extend sieve3517.shiftTest 768 192 checked3517_shiftTest_768 (by decide +kernel)

private theorem checked3517_shiftTest_1152 : every sieve3517.shiftTest 1152=true :=
  every_extend sieve3517.shiftTest 960 192 checked3517_shiftTest_960 (by decide +kernel)

private theorem checked3517_shiftTest_1344 : every sieve3517.shiftTest 1344=true :=
  every_extend sieve3517.shiftTest 1152 192 checked3517_shiftTest_1152 (by decide +kernel)

private theorem checked3517_shiftTest_1536 : every sieve3517.shiftTest 1536=true :=
  every_extend sieve3517.shiftTest 1344 192 checked3517_shiftTest_1344 (by decide +kernel)

private theorem checked3517_shiftTest_1728 : every sieve3517.shiftTest 1728=true :=
  every_extend sieve3517.shiftTest 1536 192 checked3517_shiftTest_1536 (by decide +kernel)

private theorem checked3517_shiftTest_1920 : every sieve3517.shiftTest 1920=true :=
  every_extend sieve3517.shiftTest 1728 192 checked3517_shiftTest_1728 (by decide +kernel)

private theorem checked3517_shiftTest_2112 : every sieve3517.shiftTest 2112=true :=
  every_extend sieve3517.shiftTest 1920 192 checked3517_shiftTest_1920 (by decide +kernel)

private theorem checked3517_shiftTest_2304 : every sieve3517.shiftTest 2304=true :=
  every_extend sieve3517.shiftTest 2112 192 checked3517_shiftTest_2112 (by decide +kernel)

private theorem checked3517_shiftTest_2496 : every sieve3517.shiftTest 2496=true :=
  every_extend sieve3517.shiftTest 2304 192 checked3517_shiftTest_2304 (by decide +kernel)

private theorem checked3517_shiftTest_2688 : every sieve3517.shiftTest 2688=true :=
  every_extend sieve3517.shiftTest 2496 192 checked3517_shiftTest_2496 (by decide +kernel)

private theorem checked3517_shiftTest_2880 : every sieve3517.shiftTest 2880=true :=
  every_extend sieve3517.shiftTest 2688 192 checked3517_shiftTest_2688 (by decide +kernel)

private theorem checked3517_shiftTest_3072 : every sieve3517.shiftTest 3072=true :=
  every_extend sieve3517.shiftTest 2880 192 checked3517_shiftTest_2880 (by decide +kernel)

private theorem checked3517_shiftTest_3264 : every sieve3517.shiftTest 3264=true :=
  every_extend sieve3517.shiftTest 3072 192 checked3517_shiftTest_3072 (by decide +kernel)

theorem checked3517_shiftTest_3456 : every sieve3517.shiftTest 3456=true :=
  every_extend sieve3517.shiftTest 3264 192 checked3517_shiftTest_3264 (by decide +kernel)

#print axioms checked3517_shiftTest_3456


end OMA.SemiMagicCubes.Scale133Local
