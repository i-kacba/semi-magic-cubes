import WholeSquareReverseRowHeight

/-! The other root of the primitive quadratic for a reversed line. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseRowConjugate
open WholeSquareReverseRowHeight

def quadraticContent (A B C : ℤ) : ℤ := Int.gcd A (Int.gcd B C : ℤ)

private theorem dvd_content {w A B C : ℤ} :
    w ∣ quadraticContent A B C ↔ w ∣ A ∧ w ∣ B ∧ w ∣ C := by
  simp only [quadraticContent,Int.dvd_coe_gcd_iff]

/-- Taking the product with the primitive factor tX-z does not change content. -/
theorem product_content {z t u v : ℤ} (co : IsCoprime z t) :
    quadraticContent (t*u) (t*v+z*u) (z*v) = (Int.gcd u v : ℤ) := by
  let G := quadraticContent (t*u) (t*v+z*u) (z*v)
  have ⟨ha,hb,hc⟩ : G∣t*u ∧ G∣t*v+z*u ∧ G∣z*v := dvd_content.mp (dvd_refl _)
  have f : G∣z^2*u := by
    rw [show z^2*u=z*(t*v+z*u)-t*(z*v) by ring]
    exact dvd_sub (hb.mul_left _) (hc.mul_left _)
  have e : G∣t^2*v := by
    rw [show t^2*v=t*(t*v+z*u)-z*(t*u) by ring]
    exact dvd_sub (hb.mul_left _) (ha.mul_left _)
  have cancel {w a b s : ℤ} (cp : IsCoprime a b) (da : w∣a*s) (db : w∣b*s) : w∣s := by
    obtain ⟨r,q,h⟩ := cp
    rw [show s=r*(a*s)+q*(b*s) by linear_combination -s*h]
    exact dvd_add (da.mul_left _) (db.mul_left _)
  have a : G∣u := cancel (co.pow_left (m:=2)) f ha
  have b : G∣v := cancel (co.pow_right (n:=2)) hc e
  apply Int.dvd_antisymm (by dsimp [G,quadraticContent]; positivity) (by positivity)
    (Int.dvd_coe_gcd a b)
  have g₁ := Int.gcd_dvd_left u v
  have g₂ := Int.gcd_dvd_right u v
  exact dvd_content.mpr ⟨g₁.mul_left _,dvd_add (g₂.mul_left _) (g₁.mul_left _),g₂.mul_left _⟩

/-- The two coefficients of the primitive conjugate are the reduced pair
(z n + x (n-m), x+y+z). Its discriminant is a square with the stated root. -/
theorem conjugate_factor {x y z t m n K L : ℤ} (xp : 0 < x) (tp : 0 < t)
    (mp : 0 < m) (mn : m < n) (kp : 0 < K) (co : IsCoprime z t)
    (left : y=x+t*m) (right : z=x+t*n) (ratio : K*(y^3-x^3)=L*(z^3-x^3)) :
    let A := leading K L m n
    let B := middle K L m n
    let E := endpointFactor K L m n
    let G := WholeSquareReverseRowHeight.coefficientContent K L m n
    let S := x+y+z
    let N := z*n+x*(n-m)
    let d : ℤ := Int.gcd S N
    let u := S/d
    let v := N/d
    A=G*t*u ∧ B=G*(t*v+z*u) ∧ E=G*z*v ∧
      0 < u ∧ 0 < v ∧ v < n*u ∧ n < 3*v ∧
      d*(z*u-t*v)=x*y+x*z+y*z ∧
      (B/G)^2-4*(A/G)*(E/G)=(z*u-t*v)^2 ∧
      d ∣ 3*(n^2-n*(n-m)+(n-m)^2) ∧ z < 9*v^2 ∧ z^3 < 9*(E/G)^2 := by
  dsimp only
  let A := leading K L m n
  let B := middle K L m n
  let E := endpointFactor K L m n
  let G := WholeSquareReverseRowHeight.coefficientContent K L m n
  let S := x+y+z
  let N := z*n+x*(n-m)
  let d : ℤ := Int.gcd S N
  let u := S/d
  let v := N/d
  let l := n-m
  have lp : 0 < l := sub_pos.mpr mn
  have np := mp.trans mn
  have xy : x < y := by rw [left]; exact lt_add_of_pos_right _ (mul_pos tp mp)
  have yz : y < z := by rw [left,right]; gcongr
  have yp := xp.trans xy
  have zp := yp.trans yz
  have ex : x=z-t*n := by linarith only [right]
  have ey : y=z-t*l := by dsimp [l]; linarith only [left,right]
  have sp : 0 < S := by dsimp [S]; positivity
  have np' : 0 < N := by dsimp [N]; positivity
  have dpN : 0 < Int.gcd S N := Int.gcd_pos_of_ne_zero_left N sp.ne'
  have dp : 0 < d := by dsimp [d]; exact_mod_cast dpN
  have su : u*d=S := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have nv : v*d=N := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  have uv : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd dpN)
  have up : 0 < u := pos_of_mul_pos_left (by rw [su]; exact sp) dp.le
  have vp : 0 < v := pos_of_mul_pos_left (by rw [nv]; exact np') dp.le
  obtain ⟨ez,ep,_⟩ := endpoint_divisor xp tp mp mn kp co left right ratio
  change 0 < E at ep
  have root : A*z^2-B*z*t+E*t^2=0 := by
    have h := ratio
    rw [ex,ey] at h
    dsimp [A,B,E,leading,middle,endpointFactor,l]
    apply mul_left_cancel₀ tp.ne'
    dsimp [l] at h
    linear_combination h
  have ta : t∣A := by
    apply (co.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨B*z-E*t,?_⟩
    linear_combination root
  obtain ⟨a,ha⟩ := ta
  obtain ⟨b,hb⟩ := ez
  change E=z*b at hb
  have mid : B=t*b+z*a := by
    apply mul_left_cancel₀ (mul_ne_zero zp.ne' tp.ne')
    rw [ha,hb] at root
    linear_combination -root
  have cross : A*z*N=E*t*S := by
    have f := ratio
    rw [ex,ey] at f
    dsimp [A,E,N,S,leading,endpointFactor]
    rw [ex,ey]
    dsimp [l] at f ⊢
    apply mul_left_cancel₀ tp.ne'
    linear_combination (n+(n-m))*f
  have ab : a*v=b*u := by
    apply mul_left_cancel₀ (mul_ne_zero tp.ne' (mul_ne_zero zp.ne' dp.ne'))
    rw [ha,hb,←su,←nv] at cross
    linear_combination cross
  have ud : u∣a := uv.dvd_of_dvd_mul_right ⟨b,by linear_combination ab⟩
  obtain ⟨w,hw⟩ := ud
  have bw : b=w*v := by
    rw [hw] at ab
    apply mul_left_cancel₀ up.ne'
    linear_combination -ab
  have wp : 0 < w := by
    rw [hb,bw] at ep
    exact pos_of_mul_pos_left (pos_of_mul_pos_right ep zp.le) vp.le
  have ge : G=w := by
    have g₀ : G=quadraticContent A B E := by
      dsimp [G,A,B,E,WholeSquareReverseRowHeight.coefficientContent,quadraticContent]
      rw [Int.gcd_assoc]
    rw [g₀,ha,mid,hb,product_content co]
    have hw' : a=w*u := hw.trans (mul_comm _ _)
    have one := Int.isCoprime_iff_gcd_eq_one.mp uv
    rw [hw',bw,Int.gcd_mul_left,one,mul_one]
    exact (Int.eq_natAbs_of_nonneg wp.le).symm
  have hA : A=G*t*u := by rw [ha,hw,ge]; ring
  have hB : B=G*(t*v+z*u) := by rw [mid,hw,bw,ge]; ring
  have hE : E=G*z*v := by rw [hb,bw,ge]; ring
  have gap₀ : v < n*u := by
    apply lt_of_mul_lt_mul_right _ dp.le
    rw [mul_assoc,su,nv]
    have e : N-n*S=-(n*y+m*x) := by dsimp [N,S]; ring
    exact sub_neg.mp (e ▸ neg_neg_of_pos (by positivity))
  have gap₁ : n < 3*v := by
    apply lt_of_mul_lt_mul_right _ dp.le
    rw [mul_assoc,nv]
    have a₀ : d ≤ S := Int.le_of_dvd sp (Int.gcd_dvd_left ..)
    have h : n*S < 3*N := by
      have l₀ := mul_lt_mul_of_pos_left xy np
      have l₁ := mul_lt_mul_of_pos_left yz np
      have l₂ := mul_pos xp lp
      dsimp [S,N,l] at l₂ ⊢
      nlinarith only [l₀,l₁,l₂]
    exact (mul_le_mul_of_nonneg_left a₀ np.le).trans_lt h
  have discr : d*(z*u-t*v)=x*y+x*z+y*z := calc
    _ = z*S-t*N := by linear_combination z*su-t*nv
    _ = _ := by dsimp [S,N]; linear_combination z*right+x*(right-left)
  have gp : G≠0 := by rw [ge]; exact wp.ne'
  have Aq : A/G=t*u := by rw [hA,mul_assoc,Int.mul_ediv_cancel_left _ gp]
  have Bq : B/G=t*v+z*u := by rw [hB,Int.mul_ediv_cancel_left _ gp]
  have Eq : E/G=z*v := by rw [hE,mul_assoc,Int.mul_ediv_cancel_left _ gp]
  let Q := n^2-n*l+l^2
  have se : S=3*z-t*(n+l) := by dsimp [S,l]; linear_combination left-2*right
  have ne : N=z*(n+l)-t*n*l := by dsimp [N,l]; linear_combination -(n-m)*right
  have c : 3*N=(n+l)*S+t*Q := by rw [se,ne]; dsimp [Q]; ring
  have dS : d∣S := Int.gcd_dvd_left ..
  have dN : d∣N := Int.gcd_dvd_right ..
  have dq : d∣t*Q := by
    rw [show t*Q=3*N-(n+l)*S by linear_combination -c]
    exact dvd_sub (dN.mul_left _) (dS.mul_left _)
  have zg : d∣z*(3*Q) := by
    rw [show z*(3*Q)=Q*S+(n+l)*(t*Q) by rw [se]; ring]
    exact dvd_add (dS.mul_left _) (dq.mul_left _)
  have tg : d∣t*(3*Q) := by
    rw [show t*(3*Q)=3*(t*Q) by ring]
    exact dq.mul_left _
  obtain ⟨r,s,rs⟩ := co
  have gg : d∣3*Q := by
    rw [show 3*Q=r*(z*(3*Q))+s*(t*(3*Q)) by linear_combination -(3*Q)*rs]
    exact dvd_add (zg.mul_left _) (tg.mul_left _)
  have qp : 0<Q := by
    rw [show Q=n*m+l^2 by dsimp [Q,l]; ring]
    positivity
  have qcap : Q≤n^2 := by
    rw [show Q=n^2-l*m by dsimp [Q,l]; ring]
    exact sub_le_self _ (mul_nonneg lp.le mp.le)
  have dg := Int.le_of_dvd (mul_pos (by decide : (0:ℤ)<3) qp) gg
  have zv : z<3*n*v := by
    apply lt_of_mul_lt_mul_right _ np.le
    calc
      z*n < N := by
        dsimp [N]
        exact lt_add_of_pos_right _ (mul_pos xp lp)
      _ = d*v := by rw [mul_comm,nv]
      _ ≤ (3*Q)*v := mul_le_mul_of_nonneg_right dg vp.le
      _ ≤ (3*n^2)*v := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left qcap (by decide)) vp.le
      _ = (3*n*v)*n := by ring
  have zl : z<9*v^2 := zv.trans (by
    have e := mul_lt_mul_of_pos_left gap₁ (show 0<3*v by positivity)
    nlinarith only [e])
  refine ⟨hA,hB,hE,up,vp,gap₀,gap₁,discr,?_,gg,zl,?_⟩
  · rw [Aq,Bq,Eq]
    ring
  · rw [Eq]
    have e := mul_lt_mul_of_pos_left zl (pow_pos zp 2)
    nlinarith only [e]

#print axioms product_content
#print axioms conjugate_factor

end OMA.SemiMagicCubes.WholeSquareReverseRowConjugate
