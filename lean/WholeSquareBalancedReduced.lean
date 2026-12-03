import WholeSquareBalancedApprox

/-! A uniform integer height bound in the reduced three approximation coordinates. -/
namespace OMA.SemiMagicCubes.WholeSquareBalancedReduced
open WholeSquareHesseCusp (Scores)

def delta (k Q R X : ℤ) := k*(Q^3-R^3)-3*Q*X*R

theorem divisor_identity {k u v p q r g Q R X : ℤ} (st : Scores k u v p q r)
    (gp : 0<g) (sum : u+v=g*Q) (rr : r=g*R) (xx : p*q=g*X) :
    0<delta k Q R X ∧ (delta k Q R X*p^3-k*X^3)*q^3=k*X^3*(p^3-k^3) := by
  have pp := st.kp.trans st.kp'
  have qp := pp.trans_le st.pq
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have dp : 0<p^3+q^3-k^3 := by linarith only [mono st.kp',pow_pos qp 3]
  have e : delta k Q R X*g^3=k*(p^3+q^3-k^3) := by
    calc _ = k*((g*Q)^3-(g*R)^3)-3*(g*Q)*(g*X)*(g*R) := by unfold delta; ring
         _ = _ := by rw [←sum,←rr,←xx,show 3*(u+v)*(p*q)*r=3*(u+v)*(p*q*r) by ring,←st.prod]
                     linear_combination k*st.cubes
  have f : delta k Q R X*(p*q)^3=k*X^3*(p^3+q^3-k^3) := by
    rw [xx,mul_pow]; linear_combination X^3*e
  exact ⟨pos_of_mul_pos_left (e ▸ mul_pos st.kp dp) (pow_pos gp 3).le,by linear_combination f⟩

/-- An effective bound for every common divisor of u+v,r,pq, including their gcd. -/
theorem reduced_height {k u v p q r g Q R X : ℤ} (st : Scores k u v p q r)
    (gp : 0<g) (sum : u+v=g*Q) (rr : r=g*R) (xx : p*q=g*X) :
    p^3<2*k*X^3 ∧ q^3<2*k^2*X^6 ∧ g<2*k*X^2 ∧ u+v<2*k^3*Q^3 := by
  let D := delta k Q R X
  have kp := st.kp
  have pp := kp.trans st.kp'
  have qp := pp.trans_le st.pq
  have up := qp.trans st.qu
  have vp := up.trans_le st.uv
  have rp := vp.trans st.vr
  have Xp : 0<X := pos_of_mul_pos_right (xx ▸ mul_pos pp qp) gp.le
  have Qp : 0<Q := pos_of_mul_pos_right (sum ▸ add_pos up vp) gp.le
  obtain ⟨Dp,e⟩ := divisor_identity st gp sum rr xx
  change 0<D at Dp
  change (D*p^3-k*X^3)*q^3=k*X^3*(p^3-k^3) at e
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have pk : 0<p^3-k^3 := sub_pos.mpr (mono st.kp')
  have K : 0<k*X^3 := mul_pos kp (pow_pos Xp 3)
  have J : 0<D*p^3-k*X^3 := pos_of_mul_pos_left (e ▸ mul_pos K pk) (pow_pos qp 3).le
  have lo : q^3≤(D*p^3-k*X^3)*q^3 := by
    simpa using mul_le_mul_of_nonneg_right (show 1≤D*p^3-k*X^3 by omega) (pow_pos qp 3).le
  have p3 : p^3<2*k*X^3 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos qp 3)).mp
    have d := mul_le_mul_of_nonneg_right (show 1≤D by omega) (mul_pos (pow_pos pp 3) (pow_pos qp 3)).le
    nlinarith only [d,e,mul_le_mul_of_nonneg_left (mono.monotone st.pq) K.le,mul_pos K (pow_pos kp 3)]
  have q3 : q^3<2*k^2*X^6 := by
    nlinarith only [lo,e,mul_lt_mul_of_pos_left p3 K,mul_pos K (pow_pos kp 3)]
  have g3 : g<2*k*X^2 := by
    apply (mul_lt_mul_iff_left₀ Xp).mp
    apply mono.lt_iff_lt.mp
    rw [←xx]
    have eq := mul_lt_mul_of_pos_right p3 (pow_pos qp 3)
    have qt := mul_lt_mul_of_pos_left q3 (show 0<2*k*X^3 by positivity)
    nlinarith only [eq,qt,pow_pos K 3]
  have xq : X≤k*Q := by
    apply (mul_le_mul_iff_right₀ gp).mp
    have h : p*q≤k*u := (mul_le_mul_iff_left₀ rp).mp (st.prod ▸
      mul_le_mul_of_nonneg_left st.vr.le (mul_pos kp up).le)
    nlinarith only [h,xx,congrArg (fun z : ℤ => k*z) sum,mul_pos kp vp]
  refine ⟨p3,q3,g3,?_⟩
  rw [sum]
  have a := mul_lt_mul_of_pos_right g3 Qp
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Xp.le xq 2) (show 0≤2*k*Q by positivity)
  nlinarith only [a,b]

#print axioms divisor_identity
#print axioms reduced_height
end OMA.SemiMagicCubes.WholeSquareBalancedReduced
