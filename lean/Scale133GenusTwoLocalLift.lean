import Scale133GenusTwoLocalHigher
import Scale133GenusTwoLocal3517
import Scale133GenusTwoLocalSieve

/-! Lift the three classes at level 64 using the two degree-one places above 3517. -/

namespace OMA.SemiMagicCubes.Scale133Local

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def decode3517 (v : ZMod 128 × ZMod 128) : ZMod 128 × ZMod 128 :=
  (101*(106*v.1-59*v.2),101*(89*v.2-119*v.1))

def pass3517 (m : Mark (ZMod 3517)) : Bool :=
  let v := decode3517 (sieve3517.pair128 m)
  decide (Three (v.1.val%64) (v.2.val%64) → Three v.1.val v.2.val)

def pass1213 (m : Mark (ZMod 1213)) : Bool :=
  decide (sieve1213.pair128 m=sieve1213.pair128 knownA → m=knownA)

private theorem shifted3517_192 : every (sieve3517.shift128) 192=true :=
  every_extend (sieve3517.shift128) 0 192 (by rfl) (by decide +kernel)

private theorem shifted3517_384 : every (sieve3517.shift128) 384=true :=
  every_extend (sieve3517.shift128) 192 192 shifted3517_192 (by decide +kernel)

private theorem shifted3517_576 : every (sieve3517.shift128) 576=true :=
  every_extend (sieve3517.shift128) 384 192 shifted3517_384 (by decide +kernel)

private theorem shifted3517_768 : every (sieve3517.shift128) 768=true :=
  every_extend (sieve3517.shift128) 576 192 shifted3517_576 (by decide +kernel)

private theorem shifted3517_960 : every (sieve3517.shift128) 960=true :=
  every_extend (sieve3517.shift128) 768 192 shifted3517_768 (by decide +kernel)

private theorem shifted3517_1152 : every (sieve3517.shift128) 1152=true :=
  every_extend (sieve3517.shift128) 960 192 shifted3517_960 (by decide +kernel)

private theorem shifted3517_1344 : every (sieve3517.shift128) 1344=true :=
  every_extend (sieve3517.shift128) 1152 192 shifted3517_1152 (by decide +kernel)

private theorem shifted3517_1536 : every (sieve3517.shift128) 1536=true :=
  every_extend (sieve3517.shift128) 1344 192 shifted3517_1344 (by decide +kernel)

private theorem shifted3517_1728 : every (sieve3517.shift128) 1728=true :=
  every_extend (sieve3517.shift128) 1536 192 shifted3517_1536 (by decide +kernel)

private theorem shifted3517_1920 : every (sieve3517.shift128) 1920=true :=
  every_extend (sieve3517.shift128) 1728 192 shifted3517_1728 (by decide +kernel)

private theorem shifted3517_2112 : every (sieve3517.shift128) 2112=true :=
  every_extend (sieve3517.shift128) 1920 192 shifted3517_1920 (by decide +kernel)

private theorem shifted3517_2304 : every (sieve3517.shift128) 2304=true :=
  every_extend (sieve3517.shift128) 2112 192 shifted3517_2112 (by decide +kernel)

private theorem shifted3517_2496 : every (sieve3517.shift128) 2496=true :=
  every_extend (sieve3517.shift128) 2304 192 shifted3517_2304 (by decide +kernel)

private theorem shifted3517_2688 : every (sieve3517.shift128) 2688=true :=
  every_extend (sieve3517.shift128) 2496 192 shifted3517_2496 (by decide +kernel)

private theorem shifted3517_2880 : every (sieve3517.shift128) 2880=true :=
  every_extend (sieve3517.shift128) 2688 192 shifted3517_2688 (by decide +kernel)

private theorem shifted3517_3072 : every (sieve3517.shift128) 3072=true :=
  every_extend (sieve3517.shift128) 2880 192 shifted3517_2880 (by decide +kernel)

private theorem shifted3517_3264 : every (sieve3517.shift128) 3264=true :=
  every_extend (sieve3517.shift128) 3072 192 shifted3517_3072 (by decide +kernel)

theorem shifted3517 : every (sieve3517.shift128) 3456=true :=
  every_extend (sieve3517.shift128) 3264 192 shifted3517_3264 (by decide +kernel)
private theorem shifted1213_192 : every (sieve1213.shift128) 192=true :=
  every_extend (sieve1213.shift128) 0 192 (by rfl) (by decide +kernel)

private theorem shifted1213_384 : every (sieve1213.shift128) 384=true :=
  every_extend (sieve1213.shift128) 192 192 shifted1213_192 (by decide +kernel)

private theorem shifted1213_576 : every (sieve1213.shift128) 576=true :=
  every_extend (sieve1213.shift128) 384 192 shifted1213_384 (by decide +kernel)

private theorem shifted1213_768 : every (sieve1213.shift128) 768=true :=
  every_extend (sieve1213.shift128) 576 192 shifted1213_576 (by decide +kernel)

private theorem shifted1213_960 : every (sieve1213.shift128) 960=true :=
  every_extend (sieve1213.shift128) 768 192 shifted1213_768 (by decide +kernel)

theorem shifted1213 : every (sieve1213.shift128) 1152=true :=
  every_extend (sieve1213.shift128) 960 192 shifted1213_960 (by decide +kernel)
private theorem rows3517_192 : every (sieve3517.rowTestWith pass3517) 192=true :=
  every_extend (sieve3517.rowTestWith pass3517) 0 192 (by rfl) (by decide +kernel)

private theorem rows3517_384 : every (sieve3517.rowTestWith pass3517) 384=true :=
  every_extend (sieve3517.rowTestWith pass3517) 192 192 rows3517_192 (by decide +kernel)

private theorem rows3517_576 : every (sieve3517.rowTestWith pass3517) 576=true :=
  every_extend (sieve3517.rowTestWith pass3517) 384 192 rows3517_384 (by decide +kernel)

private theorem rows3517_768 : every (sieve3517.rowTestWith pass3517) 768=true :=
  every_extend (sieve3517.rowTestWith pass3517) 576 192 rows3517_576 (by decide +kernel)

private theorem rows3517_960 : every (sieve3517.rowTestWith pass3517) 960=true :=
  every_extend (sieve3517.rowTestWith pass3517) 768 192 rows3517_768 (by decide +kernel)

private theorem rows3517_1152 : every (sieve3517.rowTestWith pass3517) 1152=true :=
  every_extend (sieve3517.rowTestWith pass3517) 960 192 rows3517_960 (by decide +kernel)

private theorem rows3517_1344 : every (sieve3517.rowTestWith pass3517) 1344=true :=
  every_extend (sieve3517.rowTestWith pass3517) 1152 192 rows3517_1152 (by decide +kernel)

private theorem rows3517_1536 : every (sieve3517.rowTestWith pass3517) 1536=true :=
  every_extend (sieve3517.rowTestWith pass3517) 1344 192 rows3517_1344 (by decide +kernel)

private theorem rows3517_1728 : every (sieve3517.rowTestWith pass3517) 1728=true :=
  every_extend (sieve3517.rowTestWith pass3517) 1536 192 rows3517_1536 (by decide +kernel)

private theorem rows3517_1920 : every (sieve3517.rowTestWith pass3517) 1920=true :=
  every_extend (sieve3517.rowTestWith pass3517) 1728 192 rows3517_1728 (by decide +kernel)

private theorem rows3517_2112 : every (sieve3517.rowTestWith pass3517) 2112=true :=
  every_extend (sieve3517.rowTestWith pass3517) 1920 192 rows3517_1920 (by decide +kernel)

private theorem rows3517_2304 : every (sieve3517.rowTestWith pass3517) 2304=true :=
  every_extend (sieve3517.rowTestWith pass3517) 2112 192 rows3517_2112 (by decide +kernel)

private theorem rows3517_2496 : every (sieve3517.rowTestWith pass3517) 2496=true :=
  every_extend (sieve3517.rowTestWith pass3517) 2304 192 rows3517_2304 (by decide +kernel)

private theorem rows3517_2688 : every (sieve3517.rowTestWith pass3517) 2688=true :=
  every_extend (sieve3517.rowTestWith pass3517) 2496 192 rows3517_2496 (by decide +kernel)

private theorem rows3517_2880 : every (sieve3517.rowTestWith pass3517) 2880=true :=
  every_extend (sieve3517.rowTestWith pass3517) 2688 192 rows3517_2688 (by decide +kernel)

private theorem rows3517_3072 : every (sieve3517.rowTestWith pass3517) 3072=true :=
  every_extend (sieve3517.rowTestWith pass3517) 2880 192 rows3517_2880 (by decide +kernel)

private theorem rows3517_3264 : every (sieve3517.rowTestWith pass3517) 3264=true :=
  every_extend (sieve3517.rowTestWith pass3517) 3072 192 rows3517_3072 (by decide +kernel)

private theorem rows3517_3456 : every (sieve3517.rowTestWith pass3517) 3456=true :=
  every_extend (sieve3517.rowTestWith pass3517) 3264 192 rows3517_3264 (by decide +kernel)

theorem rows3517 : every (sieve3517.rowTestWith pass3517) 3517=true :=
  every_extend (sieve3517.rowTestWith pass3517) 3456 61 rows3517_3456 (by decide +kernel)
private theorem rows1213_192 : every (sieve1213.rowTestWith pass1213) 192=true :=
  every_extend (sieve1213.rowTestWith pass1213) 0 192 (by rfl) (by decide +kernel)

private theorem rows1213_384 : every (sieve1213.rowTestWith pass1213) 384=true :=
  every_extend (sieve1213.rowTestWith pass1213) 192 192 rows1213_192 (by decide +kernel)

private theorem rows1213_576 : every (sieve1213.rowTestWith pass1213) 576=true :=
  every_extend (sieve1213.rowTestWith pass1213) 384 192 rows1213_384 (by decide +kernel)

private theorem rows1213_768 : every (sieve1213.rowTestWith pass1213) 768=true :=
  every_extend (sieve1213.rowTestWith pass1213) 576 192 rows1213_576 (by decide +kernel)

private theorem rows1213_960 : every (sieve1213.rowTestWith pass1213) 960=true :=
  every_extend (sieve1213.rowTestWith pass1213) 768 192 rows1213_768 (by decide +kernel)

private theorem rows1213_1152 : every (sieve1213.rowTestWith pass1213) 1152=true :=
  every_extend (sieve1213.rowTestWith pass1213) 960 192 rows1213_960 (by decide +kernel)

theorem rows1213 : every (sieve1213.rowTestWith pass1213) 1213=true :=
  every_extend (sieve1213.rowTestWith pass1213) 1152 61 rows1213_1152 (by decide +kernel)

#print axioms shifted3517
#print axioms shifted1213
#print axioms rows3517
#print axioms rows1213

end OMA.SemiMagicCubes.Scale133Local
