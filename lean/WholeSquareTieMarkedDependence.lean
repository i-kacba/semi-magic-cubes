import WholeSquareParityDenominatorSupport
import WholeSquareTieAnomalous

/-! Necessary halving and denominator conditions for rank one on the
surviving parity of a tie. -/
namespace OMA.SemiMagicCubes.WholeSquareTieMarkedDependence

section Group

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private theorem triple_mark {P R U : G} {a : ℤ} (h : P=a•R+U) (t : (3:ℤ)•U=0) :
    (3:ℤ)•P=a•((3:ℤ)•R) := by
  rw [h,zsmul_add,t,add_zero,smul_comm]

theorem half_of_even_index {P R U : G} {b : ℤ}
    (h : P=b•R+U) (t : (3:ℤ)•U=0) (ev : (2:ℤ)∣b) :
    ∃ V : G, P=(2:ℤ)•V := by
  obtain ⟨j,hj⟩ := ev
  refine ⟨j•R+(2:ℤ)•U,?_⟩
  have move : (2:ℤ)•((2:ℤ)•U)=U := by
    rw [←mul_zsmul,show (2:ℤ)*2=3+1 by norm_num,add_zsmul,t,one_zsmul,zero_add]
  rw [h,zsmul_add,←mul_zsmul,←hj,move]

/-- The nonzero 2-component of the repeated mark determines the
2-component of the primitive generator and forces the singleton to halve. -/
theorem rank_one_reduction (red : G →+ H) {P Q R U V : G} {a b : ℤ}
    (co : IsCoprime a b) (hP : P=a•R+U) (hQ : Q=b•R+V)
    (tU : (3:ℤ)•U=0) (tV : (3:ℤ)•V=0)
    (hn : red ((3:ℤ)•P)≠0) (ht : (2:ℕ)•red ((3:ℤ)•P)=0)
    (hq : red ((3:ℤ)•Q)=0) :
    (2:ℤ)∣b ∧ ¬(2:ℤ)∣a ∧ red ((3:ℤ)•R)=red ((3:ℤ)•P) ∧
      ∃ W : G, Q=(2:ℤ)•W := by
  let D := red ((3:ℤ)•R)
  have pa : red ((3:ℤ)•P)=a•D := by rw [triple_mark hP tU,map_zsmul]
  have pb : b•D=0 := by
    rw [triple_mark hQ tV,map_zsmul] at hq
    exact hq
  obtain ⟨i,j,hij⟩ := co
  have de : D=i•red ((3:ℤ)•P) := by
    calc
      D = (i*a+j*b)•D := by rw [hij,one_zsmul]
      _ = i•(a•D)+j•(b•D) := by simp only [add_zsmul,mul_zsmul]
      _ = _ := by rw [←pa,pb,zsmul_zero,add_zero]
  have d2 : (2:ℕ)•D=0 := by rw [de,smul_comm (2:ℕ) i,ht,zsmul_zero]
  have dn : D≠0 := by intro e; exact hn (by rw [pa,e,zsmul_zero])
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have od : addOrderOf D=2 := addOrderOf_eq_prime d2 dn
  have be : (2:ℤ)∣b := by
    simpa [od] using (addOrderOf_dvd_iff_zsmul_eq_zero.mpr pb)
  have ao : ¬(2:ℤ)∣a := by
    intro dv
    have d : ((addOrderOf D:ℕ):ℤ)∣a := by simpa [od] using dv
    exact hn (pa.trans (addOrderOf_dvd_iff_zsmul_eq_zero.mp d))
  have da := mod_addOrderOf_zsmul D a
  rw [od] at da
  change (a%(2:ℤ))•D=a•D at da
  rw [show a%(2:ℤ)=1 by omega,one_zsmul] at da
  exact ⟨be,ao,da.trans pa.symm,half_of_even_index hQ tV be⟩

theorem primitive_index_gcd {a b : ℕ} (co : a.Coprime b) (ev : 2∣b) :
    (6*a).gcd (3*b)=6 := by
  obtain ⟨j,hj⟩ := ev
  have d : j∣b := ⟨2,by rw [hj,mul_comm]⟩
  have he : 3*b=6*j := by rw [hj]; ring
  rw [he,Nat.gcd_mul_left,(co.coprime_dvd_right d).gcd_eq_one,mul_one]

/-- If the common 3-descent class survives modulo the torsion class,
the primitive generator coefficients agree modulo three. -/
theorem common_descent_indices (χ : G →+ ZMod 3) {P Q R U V : G} {a b : ℤ}
    (hP : P=a•R+U) (hQ : Q=b•R+V) (tU : χ U=0) (tV : χ V=0)
    (e : χ P=χ Q) (n : χ P≠0) : (a:ZMod 3)=(b:ZMod 3) := by
  have ea : χ P=(a:ZMod 3)*χ R := by rw [hP,map_add,map_zsmul,tU,add_zero,zsmul_eq_mul]
  have eb : χ Q=(b:ZMod 3)*χ R := by rw [hQ,map_add,map_zsmul,tV,add_zero,zsmul_eq_mul]
  have nr : χ R≠0 := by intro z; exact n (by rw [ea,z,mul_zero])
  exact mul_right_cancel₀ nr (ea.symm.trans (e.trans eb))

/-- Odd/even coprime indices are consistent with both harmonic reductions. -/
theorem compatible_harmonic_indices {D : H} (hn : D≠0) (h2 : (2:ℕ)•D=0)
    {a b : ℤ} (ha : a%2=1) (hb : b%2=0) : a•D=D ∧ b•D=0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have o : addOrderOf D=2 := addOrderOf_eq_prime h2 hn
  have e := mod_addOrderOf_zsmul D a
  have f := mod_addOrderOf_zsmul D b
  rw [o] at e f
  change (a%(2:ℤ))•D=a•D at e
  change (b%(2:ℤ))•D=b•D at f
  rw [ha,one_zsmul] at e
  rw [hb,zero_zsmul] at f
  exact ⟨e.symm,f.symm⟩

/-- Two distinct cubic characters separate the two marked blocks
after passing to the group modulo torsion. -/
theorem separated_sum (σ : G →+ G) {U V : G} (hU : σ U=U)
    (hV : σ V=V → V=0) (h : U+V=0) : U=0 ∧ V=0 := by
  have e := congrArg σ h
  rw [map_add,map_zero,hU] at e
  have eq := add_left_cancel (e.trans h.symm)
  exact ⟨by simpa [hV eq] using h,hV eq⟩

/-- Evaluation of a fixed elliptic quotient on a primitive rank-one pair. -/
theorem coset_mark_relation {P Q R U V : G} {a b m n : ℤ}
    (hP : P=a•R+U) (hQ : Q=b•R+V) :
    m•P+n•Q=(m*a+n*b)•R+(m•U+n•V) := by
  rw [hP,hQ,zsmul_add,zsmul_add,←mul_zsmul,←mul_zsmul,add_zsmul]
  abel

end Group

/-- At the harmonic primes the two twist classes cannot lie on the
same cubic line unless the aligned twist is neutral there. -/
theorem tame_class_neutral {p : ℕ} [Fact p.Prime] {K c q : ℚ} (kn : K≠0) (qn : q≠0)
    (j : Fin 3) (e : c=K^(j:ℕ)*q^3)
    (separate : padicValRat p c%3≠0 → padicValRat p K%3=0) :
    padicValRat p c%3=0 := by
  by_contra v
  have vk := separate v
  have h := congrArg (padicValRat p) e
  rw [padicValRat.mul (pow_ne_zero _ kn) (pow_ne_zero _ qn),padicValRat.pow,padicValRat.pow] at h
  fin_cases j <;> norm_num at h <;> omega

section HalfQuartic

variable {F : Type*} [Field F]

def halfPolynomial (K X U : F) :=
  U^4-4*X*U^3-8*K^2*U-4*K^2*X

theorem half_polynomial_iff {K X U : F} (v : U^3+K^2≠0) (h4 : (4:F)≠0) :
    halfPolynomial K X U=0 ↔
      X=U*(U^3-8*K^2)/(4*(U^3+K^2)) := by
  unfold halfPolynomial
  rw [eq_div_iff (mul_ne_zero h4 v)]
  constructor <;> intro e <;> linear_combination -e

theorem double_numerator_identity (K U : F) :
    ((U^3+K^2)^2+18*K^2*(U^3+K^2)-27*K^4)^2 =
      (U*(U^3-8*K^2))^3+64*K^2*(U^3+K^2)^3 := by ring

/-- When the target ordinate is nonzero, a root of the quartic supplies
a rational source ordinate as well. -/
theorem half_ordinate {K X Y U : ℚ} (hy : Y≠0) (hv : U^3+K^2≠0)
    (e : Y^2=X^3+K^2) (root : halfPolynomial K X U=0) :
    ∃ W : ℚ, W^2=U^3+K^2 ∧
      X=U*(U^3-8*K^2)/(4*(U^3+K^2)) ∧
      Y=((U^3+K^2)^2+18*K^2*(U^3+K^2)-27*K^4)/(8*W^3) := by
  let V := U^3+K^2
  let N := V^2+18*K^2*V-27*K^4
  let W := N/(8*V*Y)
  have hx := (half_polynomial_iff hv (by norm_num)).mp root
  have mulx : X*(4*V)=U*(U^3-8*K^2) :=
    (eq_div_iff (mul_ne_zero (by norm_num) hv)).mp hx
  have eqn : N^2=64*V^3*Y^2 := by
    have k := double_numerator_identity K U
    change N^2=(U*(U^3-8*K^2))^3+64*K^2*V^3 at k
    rw [←mulx] at k
    linear_combination k-64*V^3*e
  have sw : W^2=V := by
    unfold W
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) hv) hy))).mpr
    linear_combination eqn
  have wn : W≠0 := by
    intro z
    exact hv (by simpa [z] using sw.symm)
  have den : (8:ℚ)*V*Y≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hv) hy
  have ws : 8*V*Y*W=N := by
    rw [mul_comm (8*V*Y) W]
    exact (eq_div_iff den).mp rfl
  refine ⟨W,sw,hx,?_⟩
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 wn))).mpr
  linear_combination ws+8*W*Y*sw

end HalfQuartic

open WholeSquareTieAnomalous (anomaly)

/-- In the two-mark target, a positive-dimensional anomaly for the
rank-one height test can only be an elliptic coset. -/
theorem parity_curve_anomaly {h : ℕ} (pos : 0<h) :
    anomaly 2 1 1 h ↔ h=1 := by
  unfold anomaly
  omega

theorem finite_companion_slopes {f g : ℚ} (hf : f≠0) :
    {T : ℚ | g*T^2*(T+2*f-1)=f*(2*T+(1-T)*f)}.Finite := by
  let P : Polynomial ℚ := Polynomial.monomial 3 g +
    Polynomial.monomial 2 (g*(2*f-1)) -
    Polynomial.monomial 1 (f*(2-f)) - Polynomial.monomial 0 (f^2)
  have hn : P≠0 := by
    intro z
    have hc : P.coeff 0 = -f^2 := by
      simp only [P,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_monomial] <;>
        norm_num
    rw [z,Polynomial.coeff_zero] at hc
    exact (neg_ne_zero.mpr (pow_ne_zero 2 hf)) hc.symm
  apply (Polynomial.finite_setOfPred_isRoot hn).subset
  intro T h
  change g*T^2*(T+2*f-1)=f*(2*T+(1-T)*f) at h
  change P.eval T=0
  simp only [P,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_monomial]
  linear_combination h

theorem low_joint_rank {rK rC : ℕ} (k : 0<rK) (c : 0<rC) (h : rK+rC≤2) :
    rK=1 ∧ rC=1 := by omega

theorem enlarged_vertical_obstruction {rK rC : ℕ} (h : 3≤rK+rC) (cap : rK+rC≤8) :
    anomaly 8 (8-(rK+rC)) 1 3 := by
  exact (WholeSquareTieAnomalous.vertical_at_rank_index cap).mpr h

#print axioms half_of_even_index
#print axioms rank_one_reduction
#print axioms primitive_index_gcd
#print axioms common_descent_indices
#print axioms compatible_harmonic_indices
#print axioms separated_sum
#print axioms coset_mark_relation
#print axioms tame_class_neutral
#print axioms half_polynomial_iff
#print axioms double_numerator_identity
#print axioms half_ordinate
#print axioms parity_curve_anomaly
#print axioms finite_companion_slopes
#print axioms low_joint_rank
#print axioms enlarged_vertical_obstruction

end OMA.SemiMagicCubes.WholeSquareTieMarkedDependence
