import Mathlib

/-! Algebra for the sextic infinity disk and a two-place independence test.
The analytic identification with the formal elliptic logarithm is in the note. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticDenominatorAudit

section Coordinates

variable {K : Type*} [Field K] [CharZero K]

/-- At a pole the normalized ordinate differs from plus one by the
cube of the reciprocal abscissa times an integral local expression. -/
theorem branch_error {x y z h k : K} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (hyx : y^3=x^3+h) (hzx : z^3=x^3+k) :
    let u := x*y/z
    ((2*x^3+h-u^3)/u^3)-1 = (1/u)^3*(h+2*(k-h)*(x/z)^3) := by
  intro u
  have un : u≠0 := div_ne_zero (mul_ne_zero hx hy) hz
  have gl : x^3-u^3=(k-h)*(x/z)^3 := by
    dsimp [u]
    rw [div_pow,div_pow,mul_pow]
    field_simp [hz]
    rw [hyx,hzx]
    ring
  calc
    _ = (2*x^3+h-2*u^3)/u^3 := by
      field_simp [un]
      ring
    _ = (h+2*(k-h)*(x/z)^3)/u^3 := by congr 1; linear_combination 2*gl
    _ = _ := by
      rw [div_pow (1:K) u,one_pow,one_div]
      exact (div_eq_mul_inv _ _).trans (mul_comm _ _)

/-- After rescaling by the cubic root, the coefficient of y in the
integral model is −(k−h). The model uses no division by the prime 2. -/
theorem integral_model (τ X Y κ : K) (e : Y^2=X^3+(3*X-κ)^2) :
    let x := τ^2*X/4
    let y := τ^3*(Y-3*X+κ)/8
    y^2+3*τ*x*y-(τ^3*κ/4)*y=x^3 ∧
      2*y+3*τ*x-τ^3*κ/4=τ^3*Y/4 := by
  dsimp
  constructor
  · linear_combination τ^6/64*e
  · ring

theorem chord_parameter {s r b d : K} (sn : s≠0) (rn : 1+r≠0) (dn : d≠0) :
    let x := d*s/(1+r)^2
    let y := d/2*(b/(1+r)^3-3*r/(1+r)^2+1)
    2*(1+r)*((y/x)*s)=1+b+r^3 := by
  dsimp
  field_simp [sn,rn,dn]
  ring

omit [CharZero K] in
/-- The two scaled chord coordinates extend over the reciprocal disk.
Consequently the formal parameter is a reciprocal variable times a quotient of units. -/
theorem translated_coordinates (s x slope a d : K) :
    let X := slope^2+a*slope-x
    let Y := -(slope+a)*X+d
    let L := slope*s
    X*s^2=L^2+a*L*s-x*s^2 ∧ -Y*s^3=(L+a*s)*(X*s^2)-d*s^3 := by
  dsimp
  constructor <;> ring

end Coordinates

section Disk

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Unit-valued divided difference for the doubled normalized log direction.
The two displayed divisibilities are the nonexpansion estimates for A and D. -/
theorem direction_difference (res : R →+* S) {s t As At Ds Dt U W : R}
    (rt : res t=0) (ra : res At=1) (rd : res Ds=1)
    (ha : As-At=(s-t)*U) (hd : Ds-Dt=(s-t)*W) :
    ∃ c : R, res c=1 ∧ s*Ds*At-t*Dt*As=(s-t)*c := by
  refine ⟨Ds*At+t*(W*At-Dt*U),by simp [rt,ra,rd],?_⟩
  linear_combination t*At*hd-t*Dt*ha

theorem direction_separates [IsDomain R] [Nontrivial S] (res : R →+* S)
    {s t As At Ds Dt U W : R}
    (st : s≠t) (rt : res t=0) (ra : res At=1) (rd : res Ds=1)
    (ha : As-At=(s-t)*U) (hd : Ds-Dt=(s-t)*W) :
    s*Ds*At≠t*Dt*As := by
  obtain ⟨c,cr,e⟩ := direction_difference res rt ra rd ha hd
  have cn : c≠0 := by intro z; simp [z] at cr
  intro h
  exact mul_ne_zero (sub_ne_zero.mpr st) cn (by rw [←e,h,sub_self])

end Disk

/-- Two conjugate elliptic logarithms with distinct cubic embeddings recover
both entries of the abelian logarithm. -/
theorem two_conjugates {K : Type*} [Field K] {τ σ a b x y u v : K}
    (ts : τ≠σ) (det : x*v-y*u≠0)
    (e : a*(x-τ*u)+b*(y-τ*v)=0)
    (f : a*(x-σ*u)+b*(y-σ*v)=0) : a=0 ∧ b=0 := by
  have hv : a*u+b*v=0 := by
    apply (mul_eq_zero.mp (show (τ-σ)*(a*u+b*v)=0 from ?_)).resolve_left
      (sub_ne_zero.mpr ts)
    linear_combination f-e
  have hx : a*x+b*y=0 := by linear_combination e+τ*hv
  exact ⟨(mul_eq_zero.mp (show a*(x*v-y*u)=0 from by
    linear_combination v*hx-y*hv)).resolve_right det,
    (mul_eq_zero.mp (show b*(x*v-y*u)=0 from by
      linear_combination x*hv-u*hx)).resolve_right det⟩

/-- Bound the dyadic integration denominators for n ≥ 2.
For n = 1 their valuations are at most two by direct inspection. -/
theorem dyadic_den_bound (n : ℕ) (hn : 2≤n) : 3*n+2≤2^(2*n-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(2+(j+1))-1=(2*(2+j)-1)+2 by omega,pow_add]
    change 3*(2+(j+1))+2≤2^(2*(2+j)-1)*4
    omega

/-- The reductions at two different good places can give complementary
coefficient restrictions at the same auxiliary prime. The positive integer N
annihilates the torsion putative relation, and is prime to that auxiliary prime. -/
theorem two_place_obstruction {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) (P Q : A) {ℓ N : ℕ} (p : ℓ.Prime)
    (pn : ¬ ℓ∣N) (P0 : f P=0) (Q0 : g Q=0)
    (Qord : ℓ∣addOrderOf (f Q)) (Pord : ℓ∣addOrderOf (g P))
    {a b : ℤ} (primitive : IsCoprime a b) (e : N • (a • P+b • Q)=0) : False := by
  have fq : ((N:ℤ)*b) • f Q=0 := by
    rw [← smul_smul,natCast_zsmul]
    simpa only [map_nsmul,map_add,map_zsmul,map_zero,P0,zsmul_zero,zero_add] using congrArg f e
  have gp : ((N:ℤ)*a) • g P=0 := by
    rw [← smul_smul,natCast_zsmul]
    simpa only [map_nsmul,map_add,map_zsmul,map_zero,Q0,zsmul_zero,add_zero] using congrArg g e
  have pp := Nat.prime_iff_prime_int.mp p
  have notN : ¬ (ℓ:ℤ)∣(N:ℤ) := fun h => pn (Int.natCast_dvd_natCast.mp h)
  have bd : (ℓ:ℤ)∣b := (pp.dvd_mul.mp ((Int.natCast_dvd_natCast.mpr Qord).trans
    (addOrderOf_dvd_iff_zsmul_eq_zero.mpr fq))).resolve_left notN
  have ad : (ℓ:ℤ)∣a := (pp.dvd_mul.mp ((Int.natCast_dvd_natCast.mpr Pord).trans
    (addOrderOf_dvd_iff_zsmul_eq_zero.mpr gp))).resolve_left notN
  obtain ⟨l,m,lm⟩ := primitive
  exact pp.not_dvd_one (lm ▸ dvd_add (ad.mul_left l) (bd.mul_left m))

/-- The two-place test excludes every nonzero relation modulo torsion,
provided the stated N annihilates the torsion subgroup of the source. -/
theorem two_place_independent {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) (P Q : A) {ℓ N : ℕ} (p : ℓ.Prime)
    (pn : ¬ ℓ∣N) (P0 : f P=0) (Q0 : g Q=0)
    (Qord : ℓ∣addOrderOf (f Q)) (Pord : ℓ∣addOrderOf (g P))
    (torsion : ∀ (T : A) (d : ℕ), 0<d → d • T=0 → N • T=0)
    {a b : ℤ} {n : ℕ} (np : 0<n) (e : n • (a • P+b • Q)=0) : a=0 ∧ b=0 := by
  by_contra h
  have dp : 0<Int.gcd a b := by
    by_cases q : a=0
    · exact Int.gcd_pos_of_ne_zero_right a (fun z => h ⟨q,z⟩)
    · exact Int.gcd_pos_of_ne_zero_left b q
  let d := Int.gcd a b
  let x := a/(d:ℤ)
  let y := b/(d:ℤ)
  have he : (d:ℤ)*x=a := by dsimp [d,x]; rw [mul_comm,Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)]
  have hf : (d:ℤ)*y=b := by dsimp [d,y]; rw [mul_comm,Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)]
  have cp : IsCoprime x y :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd dp)
  have hz : (d:ℤ) • (x • P+y • Q)=a • P+b • Q := by
    rw [smul_add,smul_smul,smul_smul,he,hf]
  have killed : (n*d) • (x • P+y • Q)=0 := by
    rw [Nat.mul_comm n d,mul_nsmul,← natCast_zsmul (x • P+y • Q) d,hz]
    exact e
  exact two_place_obstruction f g P Q p pn P0 Q0 Qord Pord cp
    (torsion _ _ (Nat.mul_pos np dp) killed)

#print axioms branch_error
#print axioms integral_model
#print axioms chord_parameter
#print axioms translated_coordinates
#print axioms direction_difference
#print axioms direction_separates
#print axioms two_conjugates
#print axioms dyadic_den_bound
#print axioms two_place_obstruction
#print axioms two_place_independent

end OMA.SemiMagicCubes.WholeSquareSexticDenominatorAudit
