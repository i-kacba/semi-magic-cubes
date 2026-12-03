import WholeSquareRungeJoint
import RationalGapDenominator

/-! Specialization of the two Runge invariants to each infinity branch.
The coefficient ring may be a prime-power residue ring. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint

private def q {R : Type*} [CommRing R] (x y : R) := y^2+x*y+x^2

private theorem identities (T : Data) :
    T.e*q T.x T.y=T.c*T.A*(T.z-T.x)*(T.z-T.y) ∧
    T.e*q T.x T.z=T.c*T.B*(T.y-T.x)*(T.z-T.y) ∧
    T.e*q T.y T.z=T.c*(T.B-T.A)*(T.y-T.x)*(T.z-T.x) ∧
    T.B*T.m*q T.x T.y=T.A*T.n*q T.x T.z := by
  have a : (T.y-T.x)*q T.x T.y=T.A*T.d^3 := by unfold q;linear_combination T.a
  have b : (T.z-T.x)*q T.x T.z=T.B*T.d^3 := by unfold q;linear_combination T.b
  have v : (T.z-T.y)*q T.y T.z=(T.B-T.A)*T.d^3 := by unfold q;linear_combination T.b-T.a
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 3 T.dp.ne')
    linear_combination -q T.x T.y*T.v+T.c*(T.z-T.x)*(T.z-T.y)*a
  · apply mul_right_cancel₀ (pow_ne_zero 3 T.dp.ne')
    linear_combination -q T.x T.z*T.v+T.c*(T.y-T.x)*(T.z-T.y)*b
  · apply mul_right_cancel₀ (pow_ne_zero 3 T.dp.ne')
    linear_combination -q T.y T.z*T.v+T.c*(T.y-T.x)*(T.z-T.x)*v
  · rw [T.u] at a;rw [T.w] at b
    apply mul_right_cancel₀ T.gp.ne'
    linear_combination T.B*a-T.A*b

/-- All five branch types as equations for the reduced homogeneous
coordinates [m:n] and [e:c]. The two all-distinct orientations and the
two orientations of each sole matching pair are obtained by replacing
the primitive cubic root r by its inverse. -/
theorem phase_values (T : Data) {R : Type*} [CommRing R] (f : ℤ →+* R) (r : R)
    (root : r^2+r+1=0) (ru : IsUnit r) (diff : IsUnit (r-1))
    (three : IsUnit (3:R)) (xu : IsUnit (f T.x)) (den : f (T.d^3)=0) :
    (f T.y=f T.x → f T.z=f T.x → f T.B*f T.m=f T.A*f T.n ∧ f T.e=0) ∧
    (f T.y=f T.x → f T.z=r*f T.x → f T.m=0 ∧ f T.e= -f T.A*r*f T.c) ∧
    (f T.z=f T.x → f T.y=r*f T.x → f T.n=0 ∧ f T.e=f T.B*r*f T.c) ∧
    (f T.z=r*f T.x → f T.y=r*f T.x → f T.n=f T.m ∧ f T.e= -(f T.B-f T.A)*r^2*f T.c) ∧
    (f T.y=r*f T.x → f T.z=r^2*f T.x → (r+1)*f T.m=f T.n ∧ f T.c=0) := by
  let x := f T.x
  let y := f T.y
  let z := f T.z
  obtain ⟨a,b,c,sl⟩ := identities T
  have a' : f T.e*q x y=f T.c*f T.A*(z-x)*(z-y) := by simpa [q,x,y,z] using congrArg f a
  have b' : f T.e*q x z=f T.c*f T.B*(y-x)*(z-y) := by simpa [q,x,y,z] using congrArg f b
  have c' : f T.e*q y z=f T.c*(f T.B-f T.A)*(y-x)*(z-x) := by simpa [q,x,y,z] using congrArg f c
  have sl' : f T.B*f T.m*q x y=f T.A*f T.n*q x z := by simpa [q,x,y,z] using congrArg f sl
  have u' : y-x=f T.g*f T.m := by simpa [y,x] using congrArg f T.u
  have w' : z-x=f T.g*f T.n := by simpa [z,x] using congrArg f T.w
  have v' : f T.c*((y-x)*(z-x)*(z-y))=0 := by
    have h := congrArg f T.v
    simpa only [map_mul,map_sub,den,mul_zero] using h
  have qu : IsUnit (3*x^2) := three.mul (xu.pow 2)
  have ux : IsUnit (r*x-x) := by rw [show r*x-x=(r-1)*x by ring];exact diff.mul xu
  have ux2 : IsUnit (r^2*x-r*x) := by rw [show r^2*x-r*x=r*(r*x-x) by ring]; exact ru.mul ux
  have rr : r^3=1 := by linear_combination (r-1)*root
  have rp : IsUnit (r+1) := by rw [show r+1= -(r^2) by linear_combination root]; exact (ru.pow 2).neg
  have ux3 : IsUnit (r^2*x-x) := by rw [show r^2*x-x=(r+1)*(r*x-x) by ring];exact rp.mul ux
  change (y=x → z=x → _) ∧ (y=x → z=r*x → _) ∧ (z=x → y=r*x → _) ∧
    (z=r*x → y=r*x → _) ∧ (y=r*x → z=r^2*x → _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro yh zh; rw [yh,zh] at a' sl'
    constructor
    · apply qu.mul_right_cancel;unfold q at sl';linear_combination sl'
    · apply qu.mul_right_cancel;unfold q at a';linear_combination a'
  · intro yh zh; rw [yh,zh] at a';rw [yh] at u';rw [zh] at w'
    have gu := isUnit_of_mul_isUnit_left (show IsUnit (f T.g*f T.n) from w' ▸ ux)
    constructor
    · apply gu.mul_left_cancel; linear_combination -u'
    · apply qu.mul_right_cancel;unfold q at a'
      linear_combination a'+(f T.c*f T.A*x^2)*root
  · intro zh yh; rw [yh,zh] at b';rw [yh] at u';rw [zh] at w'
    have gu := isUnit_of_mul_isUnit_left (show IsUnit (f T.g*f T.m) from u' ▸ ux)
    constructor
    · apply gu.mul_left_cancel;linear_combination -w'
    · apply qu.mul_right_cancel;unfold q at b'
      linear_combination b'-(f T.c*f T.B*x^2)*root
  · intro zh yh;rw [yh,zh] at c';rw [yh] at u';rw [zh] at w'
    have gu := isUnit_of_mul_isUnit_left (show IsUnit (f T.g*f T.m) from u' ▸ ux)
    constructor
    · apply gu.mul_left_cancel;linear_combination u'-w'
    · apply (three.mul ((ru.mul xu).pow 2)).mul_right_cancel;unfold q at c'
      linear_combination c'+(f T.c*(f T.B-f T.A)*x^2)*(3*r*(rr)+root)
  · intro yh zh;rw [yh,zh] at v';rw [yh] at u';rw [zh] at w'
    have gu := isUnit_of_mul_isUnit_left (show IsUnit (f T.g*f T.m) from u' ▸ ux)
    constructor
    · apply gu.mul_left_cancel;linear_combination w'-(r+1)*u'
    · apply ((ux.mul ux3).mul ux2).mul_right_cancel;linear_combination v'

/-- Cubes congruent modulo p^k lift a prescribed residue of a unit root
uniquely to that precision at p different from 3. -/
theorem lift_phase {p : ℕ} (hp : p.Prime) (h3 : p≠3) (k : ℕ) {x y : ℤ}
    (unit : ¬(p:ℤ)∣x) (eq : (p:ℤ)∣x-y) (cube : (p:ℤ)^k∣x^3-y^3) : (p:ℤ)^k∣x-y := by
  let Q := RationalGapDenominator.Q x y
  have no := RationalGapDenominator.Q_not_dvd hp h3 unit eq
  have cop : IsCoprime (p:ℤ) Q := by
    apply RationalGapDenominator.isCoprime_of_primes
    intro l hl lp
    have lp' : l∣p := by exact_mod_cast lp
    rwa [(Nat.prime_dvd_prime_iff_eq hl hp).mp lp']
  apply (show IsCoprime ((p:ℤ)^k) Q from cop.pow_left).dvd_of_dvd_mul_right
  simpa only [show (x-y)*Q=x^3-y^3 by dsimp [Q,RationalGapDenominator.Q];ring] using cube

#print axioms phase_values
#print axioms lift_phase
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
