import WholeSquareHesseCusp

/-! Exact integral descent on a ray of rational cyclic slope. -/
namespace OMA.SemiMagicCubes.WholeSquareBalancedRay
open WholeSquareHesseCusp (Scores)

def cubic (m n a b : ℤ) := (m^3+n^3)*b^3-a^3
def sextic (k p m n a b : ℤ) :=
  p^3*a^3*cubic m n a b-(k*m*n)^3*b^6

structure Ray (k p q r m n U a b t s : ℤ) : Prop where
  ap : 0<a
  bp : 0<b
  tp : 0<t
  sp : 0< s
  cop : IsCoprime a b
  scale : U=b*t
  reverse : r=a*t
  charge : (k*m*n)*t=a*s
  product : p*q=b^2*s
  gap : t^3*cubic m n a b=p^3+q^3-k^3

theorem decompose {k p q r m n U : ℤ} (mp : 0< m) (np : 0<n) (up : 0<U)
    (st : Scores k (m*U) (n*U) p q r) : ∃ a b t s, Ray k p q r m n U a b t s := by
  let t : ℤ := Int.gcd r U
  let a := r/t
  let b := U/t
  have rp : 0<r := (mul_pos np up).trans st.vr
  have tp' := Int.gcd_pos_of_ne_zero_left U rp.ne'
  have tp : 0<t := by dsimp [t]; exact_mod_cast tp'
  have rt : r=a*t := (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
  have ut : U=b*t := (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm
  have ap : 0<a := pos_of_mul_pos_left (rt ▸ rp) tp.le
  have bp : 0<b := pos_of_mul_pos_left (ut ▸ up) tp.le
  have cop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd tp')
  have e := st.prod
  rw [ut,rt] at e
  have prod : a*(p*q)=b^2*((k*m*n)*t) := by
    apply mul_right_cancel₀ tp.ne'; linear_combination -e
  have dv : a ∣ (k*m*n)*t := (show IsCoprime a (b^2) from cop.pow_right).dvd_of_dvd_mul_left
    (show a∣b^2*((k*m*n)*t) from ⟨p*q,prod.symm⟩)
  obtain ⟨s,es⟩ := dv
  have sp : 0< s := pos_of_mul_pos_right (es ▸ mul_pos (mul_pos (mul_pos st.kp mp) np) tp) ap.le
  have cube := st.cubes
  rw [ut,rt] at cube
  exact ⟨a,b,t,s,ap,bp,tp,sp,cop,ut,rt,es,by
    apply mul_left_cancel₀ ap.ne'; rw [es] at prod; linear_combination prod,by
    dsimp [cubic]; linear_combination cube⟩

theorem thue_identity {k p q r m n U a b t s : ℤ} (w : Ray k p q r m n U a b t s) :
    s^3*sextic k p m n a b=(k*m*n)^3*p^3*(p^3-k^3) := by
  have e := congrArg (fun z : ℤ => z^3) w.charge
  have f := congrArg (fun z : ℤ => z^3) w.product
  dsimp only [sextic]
  linear_combination -p^3*cubic m n a b*e + (k*m*n)^3*p^3*w.gap + (k*m*n)^3*f

theorem comparable_cubic {k p q r m n U a b t s J : ℤ} (w : Ray k p q r m n U a b t s)
    (mp : 0< m) (np : 0<n) (st : Scores k (m*U) (n*U) p q r) (ratio : q≤J*p) :
    0<cubic m n a b ∧ s^3*(cubic m n a b)^2 ≤ 4*(k*m*n)^6*J^3 := by
  let K := k*m*n
  let E := cubic m n a b
  have kp := st.kp
  have Kp : 0<K := mul_pos (mul_pos kp mp) np
  have pp := kp.trans st.kp'
  have qp := pp.trans_le st.pq
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ep : 0<E := pos_of_mul_pos_right
    (w.gap ▸ (show 0<p^3+q^3-k^3 by linarith only [mono st.kp',pow_pos qp 3])) (pow_pos w.tp 3).le
  have upper : t^3*E≤2*q^3 := by
    change t^3*cubic m n a b≤_; rw [w.gap]; linarith only [mono.monotone st.pq,pow_pos kp 3]
  have ba : b≤a := by
    apply (mul_le_mul_iff_left₀ w.tp).mp
    rw [←w.scale,←w.reverse]
    have up : 0<U := w.scale ▸ mul_pos w.bp w.tp
    have h : U≤n*U := by simpa using mul_le_mul_of_nonneg_right (show 1≤n by omega) up.le
    exact h.trans st.vr.le
  have qs : q^2 ≤ J*(b^2*s) := by rw [←w.product]; linear_combination mul_le_mul_of_nonneg_right ratio qp.le
  have qt := pow_le_pow_left₀ (sq_nonneg q) qs 3
  have lo : (a*s)^6*E^2≤4*K^6*q^6 := by
    rw [←w.charge]
    have sq := pow_le_pow_left₀ (mul_nonneg (pow_pos w.tp 3).le ep.le) upper 2
    linear_combination K^6 * sq
  refine ⟨ep,?_⟩
  apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos w.bp 6) (pow_pos w.sp 3))).mp
  have bb := pow_le_pow_left₀ w.bp.le ba 6
  have lb := mul_le_mul_of_nonneg_right bb (show 0 ≤ s^6*E^2 by positivity)
  have cap := mul_le_mul_of_nonneg_left qt (show 0≤4*K^6 by positivity)
  change s^3*E^2*(b^6*s^3) ≤ (4*K^6*J^3)*(b^6*s^3)
  linarith only [lb,lo,cap]

theorem reconstruct {k p q r m n U a b t s : ℤ} (mp : 0< m) (np : 0<n) (kp : 0<k)
    (pk : k<p) (pq : p≤q)
    (qu : q< m*U) (uv : m*U≤n*U) (vr : n*U<r)
    (ut : U=b*t) (rt : r=a*t) (kt : k*m*n*t=a*s) (pr : p*q=b^2*s)
    (eq : s^3*sextic k p m n a b=(k*m*n)^3*p^3*(p^3-k^3)) :
    Scores k (m*U) (n*U) p q r := by
  refine ⟨kp,pk,pq,qu,uv,vr,?_,?_⟩
  · rw [ut,rt]
    calc k*(m*(b*t))*(n*(b*t)) = (k*m*n*t)*b^2*t := by ring
         _ = _ := by rw [kt,pr]; ring
  · rw [ut,rt]
    have e := congrArg (fun z : ℤ => z^3) kt
    have f := congrArg (fun z : ℤ => z^3) pr
    have nn := (pow_pos (mul_pos (mul_pos (mul_pos kp mp) np) (kp.trans pk)) 3).ne'
    apply mul_left_cancel₀ nn
    dsimp [sextic,cubic] at eq
    linear_combination eq+p^3*((m^3+n^3)*b^3-a^3)*e-(k*m*n)^3*f

/-- A more accurate rational approximation uses the reduced denominator b
of r/U. The inequality is independent of the common scale t. -/
theorem ray_approximation {k p q r m n U a b t s : ℤ} (w : Ray k p q r m n U a b t s)
    (st : Scores k (m*U) (n*U) p q r) : 0<cubic m n a b ∧
    p^3*cubic m n a b≤2*(k*m*b)^3 := by
  have pp := st.kp.trans st.kp'
  have qp := pp.trans_le st.pq
  have big := qp.trans st.qu
  have rp := (big.trans_le st.uv).trans st.vr
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ep : 0<cubic m n a b := pos_of_mul_pos_right
    (w.gap ▸ (show 0<p^3+q^3-k^3 by linarith only [mono st.kp',pow_pos qp 3])) (pow_pos w.tp 3).le
  have prod : p*q≤k*(m*U) := (mul_le_mul_iff_left₀ rp).mp (st.prod ▸
    mul_le_mul_of_nonneg_left st.vr.le (mul_pos st.kp big).le)
  rw [w.scale] at prod
  have s1 := pow_le_pow_left₀ (mul_pos pp qp).le prod 3
  have s2 : t^3*cubic m n a b≤2*q^3 := by
    rw [w.gap]; linarith only [mono.monotone st.pq,pow_pos st.kp 3]
  refine ⟨ep,(mul_le_mul_iff_left₀ (pow_pos w.tp 3)).mp ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left s2 (pow_pos pp 3).le,s1]

#print axioms ray_approximation

#print axioms decompose
#print axioms thue_identity
#print axioms comparable_cubic
#print axioms reconstruct
end OMA.SemiMagicCubes.WholeSquareBalancedRay
