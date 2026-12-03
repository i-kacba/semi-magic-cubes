import WholeSquareRungeHeight

/-! Two shifted positive points on the same pair of cube gaps. The two
nonzero determinants use the four pole functions together. -/
namespace OMA.SemiMagicCubes.WholeSquareRunge.Joint
open WholeSquareRunge

def slopeDet (P Q : Data) := P.m*Q.n-Q.m*P.n
def valueDet (P Q : Data) := P.e*Q.c-Q.e*P.c

private theorem fixed_slope {s t u h k A B : ℚ} (sp : 0<s) (ss : s<1)
    (tp : 0<t) (up : 0<u) (hp : 0<h) (kp : 0<k)
    (a : ((t+s)^3-t^3)*h^3=A) (b : ((t+1)^3-t^3)*h^3=B)
    (a' : ((u+s)^3-u^3)*k^3=A) (b' : ((u+1)^3-u^3)*k^3=B) :
    t*h=u*k := by
  have eq : ((t+s)^3-t^3)*((u+1)^3-u^3)=((u+s)^3-u^3)*((t+1)^3-t^3) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hp.ne') (pow_ne_zero 3 kp.ne'))
    calc
      _=(((t+s)^3-t^3)*h^3)*(((u+1)^3-u^3)*k^3) := by ring
      _=(((u+s)^3-u^3)*k^3)*(((t+1)^3-t^3)*h^3) := by rw [a,b,a',b']
      _=_ := by ring
  have e : (t-u)*(s*(1-s)*(9*t*u+3*(t+u)*(1+s)+3*s))=0 := by linear_combination eq
  have z : 0<s*(1-s)*(9*t*u+3*(t+u)*(1+s)+3*s) :=
    mul_pos (mul_pos sp (sub_pos.mpr ss)) (by positivity)
  have tu := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right z.ne')
  subst u
  have coef : 0<(t+1)^3-t^3 := by nlinarith only [sq_nonneg t,tp]
  have hk := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    (mul_left_cancel₀ coef.ne' (b.trans b'.symm))
  rw [hk]

private theorem chart (t : Data) :
    let h : ℚ := (t.g:ℚ)*t.n/t.d
    let r : ℚ := (t.x:ℚ)/(t.g*t.n)
    let s : ℚ := (t.m:ℚ)/t.n
    (((r+s)^3-r^3)*h^3=(t.A:ℚ)) ∧ (((r+1)^3-r^3)*h^3=(t.B:ℚ)) ∧ r*h=(t.x:ℚ)/t.d := by
  have gn : (t.g:ℚ)≠0 := by exact_mod_cast t.gp.ne'
  have nn : (t.n:ℚ)≠0 := by exact_mod_cast (t.mp.trans t.mn).ne'
  have dn : (t.d:ℚ)≠0 := by exact_mod_cast t.dp.ne'
  have xy : (t.y:ℚ)=t.x+t.g*t.m := by exact_mod_cast (show t.y=t.x+t.g*t.m by linarith only [t.u])
  have xz : (t.z:ℚ)=t.x+t.g*t.n := by exact_mod_cast (show t.z=t.x+t.g*t.n by linarith only [t.w])
  have a : (t.y:ℚ)^3-t.x^3=t.A*t.d^3 := by exact_mod_cast t.a
  have b : (t.z:ℚ)^3-t.x^3=t.B*t.d^3 := by exact_mod_cast t.b
  rw [xy] at a;rw [xz] at b
  dsimp only
  constructor
  · field_simp [gn,nn,dn]
    linear_combination a
  constructor
  · field_simp [gn,nn,dn]
    linear_combination b
  · field_simp [gn,nn,dn]

theorem slope_separates (P Q : Data) (a : P.A=Q.A) (b : P.B=Q.B)
    (distinct : (P.x:ℚ)/P.d≠(Q.x:ℚ)/Q.d) : slopeDet P Q≠0 := by
  intro zero
  have pp := P.mp.trans P.mn; have qp := Q.mp.trans Q.mn
  have hp : (0:ℚ)<P.n := by exact_mod_cast pp
  have hq : (0:ℚ)<Q.n := by exact_mod_cast qp
  have eq : (P.m:ℚ)/P.n=(Q.m:ℚ)/Q.n := (div_eq_div_iff hp.ne' hq.ne').mpr (by
    exact_mod_cast (sub_eq_zero.mp zero : P.m*Q.n=Q.m*P.n))
  obtain ⟨pa,pb,px⟩ := chart P
  obtain ⟨qa,qb,qx⟩ := chart Q
  rw [←eq,←a] at qa; rw [←b] at qb
  have pos (R : Data) : 0<(R.x:ℚ)/(R.g*R.n) ∧ 0<(R.g:ℚ)*R.n/R.d := by
    have H := R.mp.trans R.mn;have g := R.gp;have d := R.dp;have x := R.xp
    constructor <;> positivity
  apply distinct
  rw [←px,←qx]
  exact fixed_slope (div_pos (by exact_mod_cast P.mp) hp) ((div_lt_one hp).mpr (by exact_mod_cast P.mn))
    (pos P).1 (pos Q).1 (pos P).2 (pos Q).2 pa pb qa qb

private theorem factor_decreases {a b c d : ℤ} (ap : 0<a) (ab : a<b) (ac : a<c)
    (bd : b<d) (cd : c<d) (gap : b^3-a^3=d^3-c^3) : d-c<b-a := by
  have small : b^2+b*a+a^2<d^2+d*c+c^2 := by
    nlinarith only [mul_pos (sub_pos.mpr bd) (show 0<d+b by omega),
      mul_pos (sub_pos.mpr ac) (show 0<c+a by omega),
      mul_pos (sub_pos.mpr bd) ap,mul_pos (sub_pos.mpr ac) (show 0<d by omega)]
  by_contra! h
  have ec := mul_lt_mul_of_pos_right small (sub_pos.mpr ab)
  have ed := mul_le_mul_of_nonneg_left h (show 0≤d^2+d*c+c^2 by have cp := ap.trans ac;have dd := cp.trans cd;positivity)
  nlinarith only [ec,ed,gap]

theorem value_separates (P Q : Data) (a : P.A=Q.A) (b : P.B=Q.B)
    (lt : P.x*Q.d<Q.x*P.d) : 0<valueDet P Q := by
  let x := P.x*Q.d
  let y := P.y*Q.d
  let z := P.z*Q.d
  let u := Q.x*P.d
  let v := Q.y*P.d
  let w := Q.z*P.d
  have xp : 0<x := mul_pos P.xp Q.dp
  have xy : x<y := mul_lt_mul_of_pos_right P.xy Q.dp
  have yz : y<z := mul_lt_mul_of_pos_right P.yz Q.dp
  have uv : u<v := mul_lt_mul_of_pos_right Q.xy P.dp
  have vw : v<w := mul_lt_mul_of_pos_right Q.yz P.dp
  have h1 : y^3-x^3=v^3-u^3 := by
    have t := P.a;rw [a] at t
    dsimp [y,x,v,u];linear_combination Q.d^3*t-P.d^3*Q.a
  have h2 : z^3-x^3=w^3-u^3 := by
    have t := P.b;rw [b] at t
    dsimp [z,x,w,u];linear_combination Q.d^3*t-P.d^3*Q.b
  have xu : x<u := lt
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have yv : y<v := mono.lt_iff_lt.mp (by linarith only [h1,mono xu])
  have zw : z<w := mono.lt_iff_lt.mp (by linarith only [h2,mono xu])
  have dg := factor_decreases xp xy xu yv uv h1
  have dh := factor_decreases xp (xy.trans yz) xu zw (uv.trans vw) h2
  have di := factor_decreases (xp.trans xy) yz yv zw vw (by linarith only [h1,h2])
  have prod := mul_lt_mul_of_pos_left di (mul_pos (sub_pos.mpr xy) (sub_pos.mpr (xy.trans yz)))
  have mult := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right dg (sub_pos.mpr (uv.trans vw))) (sub_pos.mpr vw)
  have mid := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left dh (sub_pos.mpr xy)) (sub_pos.mpr vw)
  have ov := mul_lt_mul_of_pos_right (mult.trans (mid.trans prod)) (mul_pos P.cp Q.cp)
  dsimp [x,y,z,u,v,w] at ov
  apply pos_of_mul_pos_left (b:=P.d^3*Q.d^3) _ (mul_pos (pow_pos P.dp 3) (pow_pos Q.dp 3)).le
  unfold valueDet
  linear_combination (norm := (ring_nf;omega)) ov + Q.c*Q.d^3*P.v-P.c*P.d^3*Q.v

private theorem budget (t : Data) : t.n^3*t.c≤3*t.B^3*t.d^3 := by
  obtain ⟨ap,ab,_⟩ := sizes t
  have bp := ap.trans ab;have cp := sub_pos.mpr ab;have np := t.mp.trans t.mn
  have p := Int.le_of_dvd (mul_pos (mul_pos (mul_pos ap bp) cp) (pow_pos t.dp 3)) (divisor_budget t)
  obtain ⟨a,b⟩ := spread_bounds t
  have r := mul_le_mul a b (mul_nonneg cp.le np.le) (mul_nonneg bp.le t.mp.le)
  apply (mul_le_mul_iff_right₀ (mul_pos ap cp)).1
  have r1 := mul_le_mul_of_nonneg_right r (mul_nonneg np.le t.cp.le)
  have r2 := mul_le_mul_of_nonneg_left p (mul_nonneg (by norm_num : (0:ℤ)≤3) (sq_nonneg t.B))
  linear_combination (norm := (ring_nf;omega)) r1+r2

/-- Two coprime numerators yield independent nonzero determinant budgets. -/
theorem joint_budget (P Q : Data) (a : P.A=Q.A) (b : P.B=Q.B) (lt : P.x*Q.d<Q.x*P.d) :
    0 < |slopeDet P Q|^3*valueDet P Q ∧
    |slopeDet P Q|^3*valueDet P Q < 9*P.B^7*(P.d*Q.d)^3 := by
  have ep := value_separates P Q a b lt
  have diff : (P.x:ℚ)/P.d<(Q.x:ℚ)/Q.d :=
    (div_lt_div_iff₀ (by exact_mod_cast P.dp) (by exact_mod_cast Q.dp)).mpr (by exact_mod_cast lt)
  have sp := abs_pos.mpr (slope_separates P Q a b diff.ne)
  refine ⟨mul_pos (pow_pos sp 3) ep,?_⟩
  have np := P.mp.trans P.mn; have nq := Q.mp.trans Q.mn
  have sg : |slopeDet P Q|<P.n*Q.n := by
    unfold slopeDet;apply abs_lt.mpr
    constructor <;> nlinarith only [mul_pos P.mp nq,mul_pos Q.mp np,
      mul_lt_mul_of_pos_right P.mn nq,mul_lt_mul_of_pos_left Q.mn np]
  have vg : valueDet P Q < P.B*(P.c*Q.c) := by
    unfold valueDet
    nlinarith only [mul_lt_mul_of_pos_right (sizes P).2.2 Q.cp,mul_pos Q.ep P.cp]
  have v1 := budget P;have v2 := budget Q;rw [←b] at v2
  have posB := (sizes P).1.trans (sizes P).2.1
  have e1 := mul_lt_mul_of_pos_right ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) sg) ep
  have e2 := mul_lt_mul_of_pos_left vg (pow_pos (mul_pos np nq) 3)
  have e3 := mul_le_mul v1 v2 (mul_nonneg (pow_nonneg nq.le 3) Q.cp.le)
    (show 0≤3*P.B^3*P.d^3 by have := P.dp; positivity)
  nlinarith only [e1,e2,mul_le_mul_of_nonneg_left e3 posB.le]

/-- Full agreement to common root depth M bounds twelve powers of M. -/
theorem matched_divisor_bound (P Q : Data) (a : P.A=Q.A) (b : P.B=Q.B)
    (lt : P.x*Q.d<Q.x*P.d) {M : ℤ} (mp : 0<M)
    (ds : M^3∣slopeDet P Q) (vs : M^3∣valueDet P Q) :
    M^12 < 9*P.B^7*(P.d*Q.d)^3 := by
  obtain ⟨prod,top⟩ := joint_budget P Q a b lt
  have vz := value_separates P Q a b lt
  have sn : 0 < |slopeDet P Q| := abs_pos.mpr (by intro h;rw [h] at prod;norm_num at prod)
  have divides : M^3 ∣ |slopeDet P Q| := by
    rcases le_total 0 (slopeDet P Q) with h|h
    · simpa only [abs_of_nonneg h] using ds
    · simpa only [abs_of_nonpos h,dvd_neg] using ds
  have dm := Int.le_of_dvd sn divides
  have vm := Int.le_of_dvd vz vs
  have low := mul_le_mul ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone dm) vm
    (pow_nonneg mp.le 3) (pow_nonneg sn.le 3)
  nlinarith only [low,top]

/-- A large shared denominator with matching phases gives a numerical
scale bound even if each of the four nonreal types occurs. For a primitive
grid d=lcm(w1,w2) and h=gcd(w1,w2) satisfy the displayed product. -/
theorem concentrated_width (P Q : Data) (a : P.A=Q.A) (b : P.B=Q.B)
    (lt : P.x*Q.d<Q.x*P.d) {d h : ℤ} (hp : 0<h)
    (width : P.d*Q.d=d*h) (shared : d≤h^2)
    (ds : h^3∣slopeDet P Q) (vs : h^3∣valueDet P Q) : d^3 < 81*P.B^14 := by
  have cap := matched_divisor_bound P Q a b lt hp ds vs
  rw [width] at cap
  have posB := (sizes P).1.trans (sizes P).2.1
  have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone shared
  have scale := mul_le_mul_of_nonneg_right cube (show 0≤9*P.B^7*h^3 by positivity)
  have cut : h^9*h^3<h^9*(9*P.B^7) := by nlinarith only [cap,scale]
  have hc := (mul_lt_mul_iff_right₀ (pow_pos hp 9)).mp cut
  have h2 := pow_lt_pow_left₀ hc (pow_nonneg hp.le 3) (by decide : 2≠0)
  nlinarith only [cube,h2]

/-- The factor left outside the measured determinant gcd, computable
without factoring the line content. -/
def residual (d v : ℤ) := d^3/(Int.gcd (d^3) v : ℤ)

theorem mismatch_bound (P Q : Data) (a : P.A=Q.A) (b : P.B=Q.B) (lt : P.x*Q.d<Q.x*P.d)
    {d : ℤ} (wp : P.d≤d) (wq : Q.d≤d) :
    d^6<9*P.B^7*(residual d (slopeDet P Q))^3*residual d (valueDet P Q) := by
  let J : ℤ := Int.gcd (d^3) (slopeDet P Q)
  let K : ℤ := Int.gcd (d^3) (valueDet P Q)
  let E := residual d (slopeDet P Q)
  let F := residual d (valueDet P Q)
  have dp := P.dp.trans_le wp
  have posG (v : ℤ) : 0<(Int.gcd (d^3) v : ℤ) := by
    have div := Int.gcd_dvd_left (d^3) v
    have hn : (Int.gcd (d^3) v : ℤ)≠0 := by intro h;rw [h,zero_dvd_iff] at div;exact (pow_pos dp 3).ne' div
    exact lt_of_le_of_ne (by positivity) hn.symm
  have je : d^3=J*E := by dsimp [E,J,residual];rw [Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
  have kf : d^3=K*F := by dsimp [F,K,residual];rw [Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
  have pe : 0<E := pos_of_mul_pos_right (je ▸ pow_pos dp 3) (posG _).le
  have pf : 0<F := pos_of_mul_pos_right (kf ▸ pow_pos dp 3) (posG _).le
  have up := value_separates P Q a b lt
  have diff := (div_lt_div_iff₀ (show (0:ℚ)<P.d by exact_mod_cast P.dp) (show (0:ℚ)<Q.d by exact_mod_cast Q.dp)).mpr
    (show (P.x:ℚ)*Q.d < Q.x*P.d by exact_mod_cast lt)
  have sp := abs_pos.mpr (slope_separates P Q a b diff.ne)
  have ds : J∣|slopeDet P Q| := by
    rcases le_total 0 (slopeDet P Q) with h|h
    · rw [abs_of_nonneg h];exact Int.gcd_dvd_right _ _
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr (Int.gcd_dvd_right _ _)
  have sj := Int.le_of_dvd sp ds
  have ku : K≤valueDet P Q := Int.le_of_dvd up (Int.gcd_dvd_right _ _)
  have low := mul_le_mul ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone sj) ku
    (posG _).le (pow_nonneg sp.le 3)
  have bp := (sizes P).1.trans (sizes P).2.1
  have high := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg P.dp.le Q.dp.le)
    (mul_le_mul wp wq Q.dp.le dp.le) 3) (show 0≤9*P.B^7 by positivity)
  have bound : J^3*K<9*P.B^7*d^6 := by nlinarith only [low,(joint_budget P Q a b lt).2,high]
  have step := mul_lt_mul_of_pos_right bound (mul_pos (pow_pos pe 3) pf)
  have left : J^3*K*(E^3*F)=d^12 := by
    calc _=(J*E)^3*(K*F) := by ring
         _=d^12 := by rw [←je,←kf];ring
  rw [left] at step
  change d^6<9*P.B^7*E^3*F
  apply (mul_lt_mul_iff_left₀ (pow_pos dp 6)).mp
  linear_combination (norm := (ring_nf;omega)) step

#print axioms slope_separates
#print axioms value_separates
#print axioms joint_budget
#print axioms matched_divisor_bound
#print axioms concentrated_width
#print axioms mismatch_bound
end OMA.SemiMagicCubes.WholeSquareRunge.Joint
