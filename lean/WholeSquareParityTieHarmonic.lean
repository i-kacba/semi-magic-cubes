import WholeSquareParityMordell
import WholeSquareTieDemjanenko
import SixGapSharpness

/-! Harmonic primes relating the surviving parity curve to the aligned tie twist. -/
namespace OMA.SemiMagicCubes.WholeSquareParityTieHarmonic

section
variable {F : Type*} [Field F]

def formA (a b M N : F) := b*N+a*M
def formB (a b M N : F) := 2*a*N+(b-a)*M
def formC (a b M N : F) := b*N+(b-a)*M
def formD (a b M N : F) := 2*(b-a)*N+a*M

theorem form_determinants (a b : F) :
    b*(b-a)-a*(2*a)=(a+b)*(b-2*a) ∧
    b*a-(b-a)*(2*(b-a))=(2*b-a)*(2*a-b) := by constructor <;> ring

theorem affine_parameters {l P Q R T : F} (pl : l*(2-P-P*Q)=Q-P)
    (rr : (1-P*Q)*R=2-P-Q) (nt : (P-1)*T=1-Q) (pn : P≠1) :
    (1+l*P)*Q=2*l+(1-l)*P ∧
    (1+(1-l)*P)*R=2*(1-l)+l*P ∧
    (1+l*P)*T=2*l-1 ∧ (1+l*P)*(T-1)= -(2*(1-l)+l*P) := by
  have pq : (1+l*P)*Q=2*l+(1-l)*P := by linear_combination -pl
  have rv : (1-P)*(1+(1-l)*P)=(1+l*P)*(1-P*Q) := by linear_combination P*pq
  have rr' : (1-P)*((1+(1-l)*P)*R)= (1-P)*(2*(1-l)+l*P) := by
    calc
      _ = ((1+l*P)*(1-P*Q))*R := by rw [←rv]; ring
      _ = _ := by linear_combination (1+l*P)*rr-pq
  have tt : (1+l*P)*T=2*l-1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr pn)
    linear_combination (1+l*P)*nt-pq
  exact ⟨pq,mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm pn)) rr',tt,by linear_combination tt⟩

theorem normalized_K {l P Q : F} (pl : l*(2-P-P*Q)=Q-P) :
    4*(Q-P)*(2-Q-P*Q)*(2-P-P*Q)=4*l*(1-l)*(2-P-P*Q)^3 := by
  have b : 2-Q-P*Q=(1-l)*(2-P-P*Q) := by linear_combination pl
  rw [←pl,b]; ring

/-- A nonzero determinant makes at least one of the two evaluations nonzero. -/
theorem forms_nonzero {r s t v M N : F} (det : r*v-s*t≠0) (prim : M≠0 ∨ N≠0) :
    r*N+s*M≠0 ∨ t*N+v*M≠0 := by
  by_contra! h
  have hn : (r*v-s*t)*N=0 := by linear_combination v*h.1-s*h.2
  have hm : (r*v-s*t)*M=0 := by linear_combination r*h.2-t*h.1
  rcases prim with m|n
  · exact (mul_ne_zero det m) hm
  · exact (mul_ne_zero det n) hn

theorem harmonic_residue {a b : F} (two : (2:F)≠0) (bn : b≠0)
    (hit : (a+b)*(2*a-b)*(a-2*b)=0) :
    4*(a/b)*(1-a/b)=(-2:F)^3 ∨ 4*(a/b)*(1-a/b)=1^3 := by
  rcases mul_eq_zero.mp hit with pair|p
  · rcases mul_eq_zero.mp pair with q|q
    · left; have eq : a = -b := by linear_combination q
      rw [eq]; field_simp [bn]; ring
    · right; have eq : a=b/2 := (eq_div_iff two).mpr (by linear_combination q)
      rw [eq]; field_simp [bn,two]; ring
  · left; have eq : a=2*b := sub_eq_zero.mp p
    rw [eq]; field_simp [bn]; ring
end

theorem cube_pair {p : ℕ} [Fact p.Prime] {a b q : ℚ} (an : a≠0) (bn : b≠0)
    (eq : b/a=q^3) (unit : padicValRat p a=0 ∨ padicValRat p b=0) :
    padicValRat p a%3=0 ∧ padicValRat p b%3=0 := by
  have eqv := congrArg (padicValRat p) eq
  rw [padicValRat.div bn an,padicValRat.pow] at eqv
  rcases unit with h|h <;> omega

/-- The arithmetic parts are independent of any Mordell-Lang or rank input. -/
theorem harmonic_support {p : ℕ} [Fact p.Prime] {A B C D N h T q r : ℚ}
    (az : A≠0) (bz : B≠0) (cz : C≠0) (dz : D≠0) (nz : N≠0) (hz : h≠0)
    (qr : B/A=q^3) (rr : D/C=r^3) (ab : padicValRat p A=0 ∨ padicValRat p B=0)
    (cd : padicValRat p C=0 ∨ padicValRat p D=0) (nv : padicValRat p N%3=0)
    (hv : padicValRat p h=0) (four : padicValRat p (4:ℚ)=0)
    (t : T=h*N/A) (tm : T-1= -D/A) : padicValRat p (4*T*(T-1))%3=0 := by
  have av := (cube_pair az bz qr ab).1
  have dv := (cube_pair cz dz rr cd).2
  have tn : T≠0 := t ▸ div_ne_zero (mul_ne_zero hz nz) az
  have t1 : T-1≠0 := tm ▸ div_ne_zero (neg_ne_zero.mpr dz) az
  have e := congrArg (padicValRat p) t
  rw [padicValRat.div (mul_ne_zero hz nz) az,padicValRat.mul hz nz] at e
  have f := congrArg (padicValRat p) tm
  rw [padicValRat.div (neg_ne_zero.mpr dz) az,padicValRat.neg] at f
  rw [padicValRat.mul (mul_ne_zero (by norm_num) tn) t1,padicValRat.mul (by norm_num) tn]
  omega

theorem integral_forms {p : ℕ} [Fact p.Prime] {a b M N : ℤ}
    (prim : (M : ZMod p)≠0 ∨ (N : ZMod p)≠0)
    (z : ((a+b)*(2*a-b)*(a-2*b) : ZMod p) ≠ 0) :
    (¬(p:ℤ) ∣ b*N+a*M ∨ ¬(p:ℤ) ∣ 2*a*N+(b-a)*M) ∧
    (¬(p:ℤ) ∣ b*N+(b-a)*M ∨ ¬(p:ℤ) ∣ 2*(b-a)*N+a*M) := by
  have a1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp z).1).1
  have a2 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp z).1).2
  have a3 := (mul_ne_zero_iff.mp z).2
  have d1 := (form_determinants (a : ZMod p) b).1
  have d2 := (form_determinants (a : ZMod p) b).2
  have k1 : (b:ZMod p)*(b-a)-a*(2*a)≠0 := d1 ▸ mul_ne_zero a1 (by intro h; apply a2; linear_combination -h)
  have k2 : (b:ZMod p)*a-(b-a)*(2*(b-a))≠0 := d2 ▸ mul_ne_zero (by intro h; apply a3; linear_combination -h) a2
  have g1 := forms_nonzero k1 prim
  have g2 := forms_nonzero k2 prim
  simpa only [←ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using And.intro g1 g2

/-- The projective determinant test covers primes dividing b as well.
The numerator and denominator of the normalized opponent value P=M/N
are primitive, and the valuation of its cube denominator N is a multiple of three. -/
theorem support_at_prime {p : ℕ} [Fact p.Prime] {a b M N : ℤ} {T q r : ℚ}
    (prim : (M : ZMod p)≠0 ∨ (N : ZMod p)≠0) (nz : (N:ℚ)≠0)
    (an : ((b*N+a*M:ℤ):ℚ)≠0) (bn : ((2*a*N+(b-a)*M:ℤ):ℚ)≠0)
    (cn : ((b*N+(b-a)*M:ℤ):ℚ)≠0) (dn : ((2*(b-a)*N+a*M:ℤ):ℚ)≠0)
    (qr : ((2*a*N+(b-a)*M:ℤ):ℚ)/((b*N+a*M:ℤ):ℚ)=q^3)
    (rr : ((2*(b-a)*N+a*M:ℤ):ℚ)/((b*N+(b-a)*M:ℤ):ℚ)=r^3)
    (nv : padicValRat p (N:ℚ)%3=0) (four : padicValRat p (4:ℚ)=0)
    (t : T=((2*a-b:ℤ):ℚ)*(N:ℚ)/((b*N+a*M:ℤ):ℚ))
    (tm : T-1= -((2*(b-a)*N+a*M:ℤ):ℚ)/((b*N+a*M:ℤ):ℚ))
    (escape : padicValRat p (4*T*(T-1))%3≠0) :
    ((a+b)*(2*a-b)*(a-2*b) : ZMod p)=0 := by
  by_contra outside
  have unit {x : ℤ} (h : ¬(p:ℤ) ∣ x) : padicValRat p (x:ℚ)=0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd h,Nat.cast_zero]
  obtain ⟨ab,cd⟩ := integral_forms prim outside
  have h0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp outside).1).2
  have h1 : ¬(p:ℤ)∣2*a-b := by
    intro d; apply h0
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (2*a-b) p).mpr d
  have h2 : ((2*a-b:ℤ):ℚ)≠0 := by
    exact_mod_cast (show 2*a-b≠0 from fun z => h1 (z ▸ dvd_zero _))
  exact escape (harmonic_support an bn cn dn nz h2 qr rr (ab.imp unit unit) (cd.imp unit unit)
    nv (unit h1) four t tm)

theorem harmonic_cube_lift {p : ℕ} [Fact p.Prime] {H a : ℤ}
    (simple : ¬(p:ℤ)∣3*a^2) (res : (a : ZMod p)^3=(H : ZMod p)) :
    ∃ z : ℤ_[p], z^3=H := by
  apply SixGapSharpness.cube_of_mod_p simple
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast; rw [res,sub_self]

theorem anchor_24 : (48:ℚ)^2=12^3+24^2 ∧ (4:ℚ)*(1/3)*(1-1/3)=24*(1/3)^3 := by norm_num

/-- Orders on the control where lambda approaches -1, the normalized
opponent P approaches 1 more closely, and each axial radicand is near 1. -/
theorem depth_control {e n s : ℤ} (he : 0 < e) (es : e < s) (sn : s < n) :
    0 < s ∧ 0 < -e+s ∧ 0 < (n+e)-s ∧ 0 < -e+(n+e)-s ∧ -e+(-e) = -2*e := by omega

theorem control_factors (P l : ℚ) :
    (1+l*P)-(2*l+(1-l)*P)=(1-2*l)*(1-P) ∧
    (1+l*P)-P*(2*l+(1-l)*P)=(1-P)*(1+(1-l)*P) ∧
    1+l*P=(1+l)+l*(P-1) := by exact ⟨by ring,by ring,by ring⟩

theorem fixed_twist_parameter {x y k : ℚ} (yn : y+k≠0)
    (eq : y^2=x^3+k^2) :
    let l := (y-k)/(y+k)
    4*l*(1-l)=k*(2*x/(y+k))^3 ∧ l+1=2*y/(y+k) := by
  dsimp only
  constructor
  · field_simp [yn]; linear_combination 8*k*eq
  · field_simp [yn]; ring

/-- The negative double of (12,48) realizes a harmonic prime on the fixed
24-twist. At P=1 the real slope is strictly greater than 1. -/
theorem control_61 :
    let l : ℚ := -125/3
    ((-183/8:ℚ)^2=(-15/4:ℚ)^3+24^2) ∧
    ((-183/8:ℚ)-24)/((-183/8:ℚ)+24)=l ∧
    4*l*(1-l)=24*(-20/3:ℚ)^3 ∧ l+1=61*(-2/3:ℚ) ∧
    (2*l-1)/(1+l)=253/122 ∧ 1<(253/122:ℚ) := by norm_num

theorem control_real : (3:ℚ)=(2*(-8/3)-1)/(1+(-8/3)*(7/6)) ∧
    (1:ℚ)/2=(2*(-8/3)+(1-(-8/3))*(7/6))/(1+(-8/3)*(7/6)) ∧
    (4:ℚ)=(2*(-5)-1)/(1+(-5)*(3/4)) ∧
    (2:ℚ)=(2*(-5)+(1-(-5))*(3/4))/(1+(-5)*(3/4)) := by norm_num

#print axioms depth_control
#print axioms control_factors
#print axioms fixed_twist_parameter
#print axioms control_real
#print axioms control_61
#print axioms form_determinants
#print axioms affine_parameters
#print axioms normalized_K
#print axioms forms_nonzero
#print axioms harmonic_residue
#print axioms cube_pair
#print axioms harmonic_support
#print axioms integral_forms
#print axioms support_at_prime
#print axioms harmonic_cube_lift
#print axioms anchor_24

end OMA.SemiMagicCubes.WholeSquareParityTieHarmonic

