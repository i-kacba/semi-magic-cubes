import WholeSquareRunge

namespace OMA.SemiMagicCubes.WholeSquareRunge
variable (t : Data)
local notation "x" => t.x
local notation "y" => t.y
local notation "z" => t.z
local notation "d" => t.d
local notation "A" => t.A
local notation "B" => t.B
local notation "C" => t.B-t.A
local notation "g" => t.g
local notation "m" => t.m
local notation "n" => t.n
local notation "e" => t.e
local notation "c" => t.c

theorem divisor_budget : m*n*(n-m)*c ∣ A*B*(B-A)*d^3 := by
  let L := A*B*(B-A)
  let N := m*n*(n-m)
  have f (i j k : ℤ) (factor : j-i=g*k) (h : j^3-i^3=A*d^3) : k∣A*d^3 :=
    ⟨g*(j^2+j*i+i^2),by rw [←h,show j^3-i^3=(j-i)*(j^2+j*i+i^2) by ring,factor];ring⟩
  have am := f x y m t.u t.a
  have bn : n∣B*d^3 := ⟨g*(z^2+z*x+x^2),by rw [←t.b,show z^3-x^3=(z-x)*(z^2+z*x+x^2) by ring,t.w];ring⟩
  have cv : (n-m)∣(B-A)*d^3 := ⟨g*(z^2+z*y+y^2),by
    rw [show (B-A)*d^3=z^3-y^3 by linear_combination t.a-t.b,
      show z^3-y^3=(z-y)*(z^2+z*y+y^2) by ring,differences t];ring⟩
  have da : m∣L*d^3 := by
    rw [show L*d^3=A*d^3*(B*(B-A)) by dsimp [L];ring]
    exact dvd_mul_of_dvd_left am _
  have db : n∣L*d^3 := by
    rw [show L*d^3=B*d^3*(A*(B-A)) by dsimp [L];ring]
    exact dvd_mul_of_dvd_left bn _
  have dv : (n-m)∣L*d^3 := by
    rw [show L*d^3=(B-A)*d^3*(A*B) by dsimp [L];ring]
    exact dvd_mul_of_dvd_left cv _
  have ca : IsCoprime m (n-m) := by
    obtain ⟨i,j,h⟩ := t.cop; exact ⟨i+j,j,by linear_combination h⟩
  have cb : IsCoprime n (n-m) := by
    obtain ⟨i,j,h⟩ := t.cop; exact ⟨i+j,-i,by linear_combination h⟩
  obtain ⟨k,hk⟩ : N∣L*d^3 := (ca.mul_left cb).mul_dvd (t.cop.mul_dvd da db) dv
  have f0 := t.v; rw [t.u,t.w,differences t] at f0
  have Np : 0 < N := mul_pos (mul_pos t.mp (t.mp.trans t.mn)) (sub_pos.mpr t.mn)
  have qe : k*e=c*(L*g^3) := by
    apply mul_left_cancel₀ Np.ne'
    calc N*(k*e)=(L*d^3)*e := by rw [hk];ring
         _=N*(c*(L*g^3)) := by dsimp [N];linear_combination -L*f0
  obtain ⟨v,hv⟩ : c∣k := t.frac.symm.dvd_of_dvd_mul_right (show c∣k*e from ⟨L*g^3,qe⟩)
  exact ⟨v,by change L*d^3=N*c*v; rw [hk,hv];ring⟩

/-- Uniform power saving in the denominator of the ratio of root gaps. -/
theorem sublinear : n^7≤27*B^8*d^6 := by
  obtain ⟨ap,ab,_⟩ := sizes t
  have bp := ap.trans ab; have vp := sub_pos.mpr ab
  have np := t.mp.trans t.mn
  have p := Int.le_of_dvd (mul_pos (mul_pos (mul_pos ap bp) vp) (pow_pos t.dp 3)) (divisor_budget t)
  obtain ⟨a,b⟩ := spread_bounds t
  have r := mul_le_mul a b (mul_nonneg vp.le np.le) (mul_nonneg bp.le t.mp.le)
  have c1 : n^3*c≤3*B^3*d^3 := by
    apply (mul_le_mul_iff_right₀ (mul_pos ap vp)).1
    have r1 := mul_le_mul_of_nonneg_right r (mul_nonneg np.le t.cp.le)
    have r2 := mul_le_mul_of_nonneg_left p (mul_nonneg (by norm_num : (0:ℤ)≤3) (sq_nonneg B))
    linear_combination (norm := (ring_nf; omega)) r1+r2
  have z1 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg np.le 3) t.cp.le) c1 2
  have z2 := mul_le_mul_of_nonneg_left (denominator_bound t) (pow_nonneg np.le 6)
  have z3 := mul_le_mul_of_nonneg_left z1 (mul_nonneg (by norm_num : (0:ℤ)≤3) (sq_nonneg B))
  linear_combination (norm := (ring_nf; omega)) z2+z3

theorem missing_bound (h : m∣A ∨ n∣B ∨ (n-m)∣B-A ∨ c=1) : n≤3*B^2 := by
  obtain ⟨ap,ab,_⟩ := sizes t; have bp := ap.trans ab
  obtain ⟨a,b⟩ := spread_bounds t
  have b1 : B≤B^2 := by nlinarith only [sq_nonneg (B-1),bp]
  rcases h with ha|hb|hc|hc
  · have := Int.le_of_dvd ap ha
    have hn : n≤B := (mul_le_mul_iff_right₀ ap).1 (by nlinarith only [a,mul_le_mul_of_nonneg_left this bp.le])
    omega
  · have := Int.le_of_dvd bp hb;omega
  · have := Int.le_of_dvd (sub_pos.mpr ab) hc
    have hn : n≤3*B := (mul_le_mul_iff_right₀ (sub_pos.mpr ab)).1
      (by nlinarith only [b,mul_le_mul_of_nonneg_left this (show 0≤3*B by omega)])
    omega
  · simpa [hc] using denominator_bound t

/-- Given coprime positive roots x and d, recover the original integral
scale and last column from the height of m/n. -/
theorem reconstruct (prim : IsCoprime x d) {X : ℤ} (BX : B≤X^3) :
    (d≤3*B*n^2 ∧ z≤3*X*B*n^2) ∧ (d≤3*B*c*n ∧ z≤3*X*B*c*n) := by
  obtain ⟨k,P,Q,kp,Pp,Qp,xk,gk,pq⟩ := reduced t.xp t.gp
  obtain ⟨ap,ab,_⟩ := sizes t; have bp := ap.trans ab
  have np := t.mp.trans t.mn
  have yk : y=k*(P+Q*m) := by linear_combination t.u+xk+m*gk
  have zk : z=k*(P+Q*n) := by linear_combination t.w+xk+n*gk
  have kd : IsCoprime k d := prim.of_isCoprime_of_dvd_left ⟨P,xk⟩
  have k3 : k^3∣B := (show IsCoprime (k^3) (d^3) from kd.pow_left.pow_right).dvd_of_dvd_mul_right
    (show k^3∣B*d^3 from ⟨(P+Q*n)^3-P^3,by rw [←t.b,zk,xk];ring⟩)
  have kb := Int.le_of_dvd bp k3
  have kX := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp (kb.trans BX)
  have h : B*((P+Q*m)^3-P^3)=A*((P+Q*n)^3-P^3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 kp.ne')
    have f := t.a; have eqB := t.b; rw [xk,yk] at f;rw [xk,zk] at eqB
    linear_combination B*f-A*eqB
  let a := 3*(B*m-A*n)
  let b := 3*(B*m^2-A*n^2)
  let f := B*m^3-A*n^3
  have poly : a*P^2+b*P*Q+f*Q^2=0 := by
    apply (mul_eq_zero.mp (show Q*(a*P^2+b*P*Q+f*Q^2)=0 by dsimp [a,b,f];linear_combination h)).resolve_left Qp.ne'
  have sign_a : 0 < a := by
    have d1 := t.a; have d2 := t.b
    have f1 : g*m*(y^2+y*x+x^2)=A*d^3 := by rw [←t.u];linear_combination d1
    have f2 : g*n*(z^2+z*x+x^2)=B*d^3 := by rw [←t.w];linear_combination d2
    have pos := mul_pos (mul_pos (mul_pos (mul_pos t.gp t.mp) np) (sub_pos.mpr t.yz)) (show 0 < z+y+x by linarith [t.xp,t.xy,t.yz])
    have pos' : 0<(B*m-A*n)*d^3 := by linear_combination (norm := (ring_nf; omega)) pos-n*f1+m*f2
    dsimp [a]; have := pos_of_mul_pos_left pos' (pow_nonneg t.dp.le 3);omega
  have qdvd : Q∣a := (pq.symm.pow_right).dvd_of_dvd_mul_right
    (show Q∣a*P^2 from ⟨-(b*P+f*Q),by linear_combination poly⟩)
  let W := P+Q*n
  have Wp : 0<W := add_pos Pp (mul_pos Qp np)
  have ale : Q≤a := Int.le_of_dvd sign_a qdvd
  have tail : 0≤a*n^2-b*n+f := by
    have pos1 : 0<B*m-A*n := by dsimp [a] at sign_a;omega
    have v := sub_pos.mpr t.mn
    have u1 := mul_nonneg pos1.le (sq_nonneg n)
    have u2 := mul_nonneg (mul_nonneg bp.le v.le)
      (show 0≤n^2-(n-m)^2 by nlinarith only [mul_pos t.mp (show 0<2*n-m by linarith only [np,t.mn])])
    dsimp [a,b,f]; nlinarith only [u1,u2]
  have proj : a*W^2=(2*a*n-b)*Q*W-(a*n^2-b*n+f)*Q^2 := by dsimp [W];linear_combination poly
  have lin : a*W≤(2*a*n-b)*Q := by
    apply (mul_le_mul_iff_left₀ Wp).1
    nlinarith only [proj,mul_nonneg tail (sq_nonneg Q)]
  have lc : 2*a*n-b≤3*B*n^2 := by
    dsimp [a,b]; nlinarith only [mul_nonneg bp.le (sq_nonneg (n-m)),mul_nonneg ap.le (sq_nonneg n)]
  have bound : W≤3*B*n^2 := by
    apply (mul_le_mul_iff_right₀ sign_a).1
    nlinarith only [lin,mul_le_mul_of_nonneg_right lc Qp.le,
      mul_le_mul_of_nonneg_left ale (show 0≤3*B*n^2 by positivity)]
  have direct : 3*e*P=((B*c-e)*m-(A*c+e)*n)*Q := by
    have bu : B*c*(y-x)-A*c*(z-x)=e*(3*x+(z-x)+(y-x)) := by
      apply mul_right_cancel₀ (pow_ne_zero 3 t.dp.ne')
      linear_combination -c*(y-x)*t.b+c*(z-x)*t.a+(3*x+(z-x)+(y-x))*t.v
    rw [t.u,t.w,gk,xk] at bu
    apply mul_right_cancel₀ kp.ne'
    linear_combination -bu
  have q3 : Q≤3*e := Int.le_of_dvd (by have := t.ep;omega) (pq.symm.dvd_of_dvd_mul_right
    (show Q∣3*e*P from ⟨_,by rw [direct,mul_comm _ Q]⟩))
  have er := (sizes t).2.2
  have ej := t.ep
  have rc : (B*c-e)*m-(A*c+e)*n+3*e*n≤3*B*c*n := by
    nlinarith only [mul_nonneg (mul_nonneg bp.le t.cp.le) (sub_pos.mpr t.mn).le,
      mul_nonneg (mul_nonneg ap.le t.cp.le) np.le,mul_nonneg ej.le t.mp.le,mul_le_mul_of_nonneg_right er.le np.le]
  have bd2 : W≤3*B*c*n := by
    apply (mul_le_mul_iff_right₀ (show 0<3*e by omega)).1
    dsimp [W]
    nlinarith only [direct,mul_le_mul_of_nonneg_right rc Qp.le,
      mul_le_mul_of_nonneg_left q3 (show 0≤3*B*c*n by have := t.cp; positivity)]
  have finish {M : ℤ} (h : W≤M) : d≤M ∧ z≤X*M := by
    have Mp := Wp.trans_le h
    have z1 : z≤k*M := zk ▸ mul_le_mul_of_nonneg_left h kp.le
    have cube := pow_le_pow_left₀ (t.xp.trans (t.xy.trans t.yz)).le z1 3
    have du : d^3≤M^3 := by
      apply (mul_le_mul_iff_right₀ bp).1
      have kh := mul_le_mul_of_nonneg_right kb (pow_nonneg Mp.le 3)
      nlinarith only [cube,kh,t.b,pow_pos t.xp 3]
    exact ⟨(Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp du,
      z1.trans (mul_le_mul_of_nonneg_right kX Mp.le)⟩
  simpa only [mul_assoc,mul_left_comm,mul_comm] using And.intro (finish bound) (finish bd2)

theorem one_branch_height (sm : m∣A ∨ n∣B ∨ (n-m)∣B-A ∨ c=1)
    (prim : IsCoprime x d) {X : ℤ} (BX : B≤X^3) : d≤27*B^3 ∧ z≤27*X*B^3 := by
  obtain ⟨ap,ab,_⟩ := sizes t
  have bp := ap.trans ab
  have xp : 0<X := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp (by simpa using bp.trans_le BX)
  have np := t.mp.trans t.mn
  obtain ⟨⟨d1,z1⟩,⟨d2,z2⟩⟩ := reconstruct t prim BX
  obtain ⟨a,b⟩ := spread_bounds t
  rcases sm with h|h|h|h
  · have hn : n≤B := (mul_le_mul_iff_right₀ ap).1 (by nlinarith only [a,mul_le_mul_of_nonneg_left (Int.le_of_dvd ap h) bp.le])
    have hn' : n≤3*B := by omega
    have q := pow_le_pow_left₀ np.le hn' 2
    exact ⟨by nlinarith only [d1,mul_le_mul_of_nonneg_left q bp.le],
      by nlinarith only [z1,mul_le_mul_of_nonneg_left q (mul_nonneg xp.le bp.le)]⟩
  · have hn : n≤3*B := by have := Int.le_of_dvd bp h;omega
    have q := pow_le_pow_left₀ np.le hn 2
    exact ⟨by nlinarith only [d1,mul_le_mul_of_nonneg_left q bp.le],
      by nlinarith only [z1,mul_le_mul_of_nonneg_left q (mul_nonneg xp.le bp.le)]⟩
  · have hn : n≤3*B := (mul_le_mul_iff_right₀ (sub_pos.mpr ab)).1
      (by nlinarith only [b,mul_le_mul_of_nonneg_left (Int.le_of_dvd (sub_pos.mpr ab) h) (show 0≤3*B by omega)])
    have q := pow_le_pow_left₀ np.le hn 2
    exact ⟨by nlinarith only [d1,mul_le_mul_of_nonneg_left q bp.le],
      by nlinarith only [z1,mul_le_mul_of_nonneg_left q (mul_nonneg xp.le bp.le)]⟩
  · have hn : n≤3*B^2 := by simpa [h] using denominator_bound t
    rw [h] at d2 z2
    exact ⟨by nlinarith only [d2,mul_le_mul_of_nonneg_left hn bp.le,pow_pos bp 3],
      by nlinarith only [z2,mul_le_mul_of_nonneg_left hn (mul_nonneg xp.le bp.le),mul_pos xp (pow_pos bp 3)]⟩

#print axioms one_branch_height
#print axioms divisor_budget
#print axioms sublinear
#print axioms missing_bound
#print axioms reconstruct
end OMA.SemiMagicCubes.WholeSquareRunge
