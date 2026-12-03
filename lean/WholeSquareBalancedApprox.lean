import WholeSquareHesseCusp

/-! The two real linear forms near the equal-cycle direction. -/
namespace OMA.SemiMagicCubes.WholeSquareBalancedApprox
open WholeSquareHesseCusp (Scores)

noncomputable def first (α u v r : ℝ) := r/α-(u+v)/2
noncomputable def second (α k u v r x : ℝ) := r/α+α*x/k-(u+v)

theorem identities {α k u v p q r : ℝ} (ar : α^3=2) (kp : 0<k)
    (prod : k*u*v=p*q*r) (cube : k^3+u^3+v^3=p^3+q^3+r^3) :
    let S := u+v
    let h := v-u
    let t := r/α
    8*(t^3-(S/2)^3)=3*S*h^2-4*(p^3+q^3-k^3) ∧
    t*second α k u v r (p*q)=(first α u v r)^2-h^2/4 := by
  dsimp only [first,second]
  have an : α≠0 := by intro z; rw [z] at ar; norm_num at ar
  constructor
  · rw [div_pow,ar]; linear_combination -4*cube
  · field_simp [an,kp.ne']; linear_combination -16*α^2*prod

/-- A scaled, absolute-value form of the simultaneous approximation inequality.
The integer theta in an application can also be replaced by a positive real. -/
theorem product_bound {α : ℝ} (ar : α^3=2) (a1 : 1≤α) (a2 : α≤2)
    {k u v p q r : ℤ} (st : Scores k u v p q r) (near : v≤2*u)
    (θ : ℝ) (one : 1≤θ) (prec : θ*(1+(v:ℝ)-u)^2*u≤(p:ℝ)^3) :
    let L := first α u v r
    let W := second α k u v r ((p:ℝ)*q)
    θ*(1+(v:ℝ)-u)^2*|L| ≤ 4*(k:ℝ)^3 ∧
    θ*|(u:ℝ)+v| * |L| * |W| ≤ 420*(k:ℝ)^9 := by
  let S : ℝ := u+v
  let h : ℝ := v-u
  let M := 1+h
  let t : ℝ := r/α
  let w := S/2
  let L := first α u v r
  let W := second α k u v r ((p:ℝ)*q)
  let δ : ℝ := (p:ℝ)^3+(q:ℝ)^3-(k:ℝ)^3
  have K : (1:ℝ)≤k := by exact_mod_cast st.kp
  have kp : (0:ℝ)<k := by linarith
  have pk : (k:ℝ)<p := by exact_mod_cast st.kp'
  have pp := kp.trans pk
  have pq : (p:ℝ)≤q := by exact_mod_cast st.pq
  have qp := pp.trans_le pq
  have up : (0:ℝ)<u := qp.trans (by exact_mod_cast st.qu)
  have uv : (u:ℝ)≤v := by exact_mod_cast st.uv
  have vv : (v:ℝ)≤2*u := by exact_mod_cast near
  have vr : (v:ℝ)<r := by exact_mod_cast st.vr
  have θp : 0<θ := by linarith
  have ap : 0<α := by linarith
  have hp : 0≤h := sub_nonneg.mpr uv
  have m1 : 1≤M := by dsimp [M]; linarith
  have mp : 0<M := by linarith
  have tp : 0<t := div_pos ((up.trans_le uv).trans vr) ap
  have leg : (u:ℝ)≤2*t := by
    have e : t*α=(r:ℝ) := div_mul_cancel₀ _ ap.ne'
    linarith only [mul_le_mul_of_nonneg_left a2 tp.le,e,uv,vr]
  have wp : (u:ℝ)≤w := by dsimp [w,S]; linarith
  have su : S≤3*u := by dsimp [S]; linarith only [vv]
  have prod : (k:ℝ)*u*v=(p:ℝ)*q*r := by exact_mod_cast st.prod
  have cube : (k:ℝ)^3+(u:ℝ)^3+(v:ℝ)^3=(p:ℝ)^3+(q:ℝ)^3+(r:ℝ)^3 := by exact_mod_cast st.cubes
  obtain ⟨cubeE,productE⟩ := identities ar kp prod cube
  change 8*(t^3-w^3)=3*S*h^2-4*δ at cubeE
  change t*W=L^2-h^2/4 at productE
  have dp : 0<δ := by dsimp [δ]; linarith only [pow_lt_pow_left₀ pk kp.le (by decide : 3≠0),pow_pos qp 3]
  have bound : (p:ℝ)*q≤k*u := (mul_le_mul_iff_left₀ ((up.trans_le uv).trans vr)).mp
    (prod ▸ mul_le_mul_of_nonneg_left vr.le (mul_pos kp up).le)
  have p2 : (p:ℝ)^2≤k*u :=
    (by simpa only [pow_two] using (mul_le_mul_of_nonneg_left pq pp.le).trans bound)
  have small : θ*M^2*u≤(p:ℝ)^3 := by convert prec using 1 <;> dsimp [M,h] <;> ring
  have τ4 : θ^2*M^4≤(k:ℝ)^3*u := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos up)).mp
    have e := pow_le_pow_left₀ (show 0≤θ*M^2*u by positivity) small 2
    have f := pow_le_pow_left₀ (sq_nonneg (p:ℝ)) p2 3
    nlinarith only [e,f]
  have mh : h^2≤M^2 := by dsimp [M]; nlinarith only [hp]
  have tau : θ≤θ^2 := by nlinarith only [mul_le_mul_of_nonneg_left one θp.le]
  have h4 : θ*M^2*h^2≤(k:ℝ)^3*u := by
    calc _ ≤ θ^2*M^2*M^2 := by gcongr
         _ = θ^2*M^4 := by ring
         _ ≤ _ := τ4
  have derr : θ*M^2*δ≤2*(k:ℝ)^3*u^2 := by
    apply (mul_le_mul_iff_left₀ up).mp
    have d2 : δ≤2*(q:ℝ)^3 := by dsimp [δ]; linarith only [pow_le_pow_left₀ pp.le pq 3,pow_pos kp 3]
    have cr := pow_le_pow_left₀ (mul_pos pp qp).le bound 3
    have lhs := mul_le_mul small d2 dp.le (pow_pos pp 3).le
    nlinarith only [lhs,cr]
  have diff : L=t-w := rfl
  have le : |L| * (u:ℝ)^2 ≤ 2*u*h^2+δ := by
    have lo : (u:ℝ)^2≤t^2+t*w+w^2 := by
      nlinarith only [pow_le_pow_left₀ up.le wp 2,sq_nonneg t,mul_pos tp (up.trans_le wp)]
    have id : 8*(L*(t^2+t*w+w^2))=3*S*h^2-4*δ := by rw [diff]; linear_combination cubeE
    have va := (abs_le.mpr (show -(8*(2*u*h^2+δ))≤3*S*h^2-4*δ ∧
        3*S*h^2-4*δ≤8*(2*u*h^2+δ) by
      constructor <;> nlinarith only [dp,mul_le_mul_of_nonneg_right su (sq_nonneg h),
        mul_nonneg (add_nonneg up.le (up.trans_le uv).le) (sq_nonneg h),show 0≤(u:ℝ)*h^2 by positivity]))
    have mag := congrArg abs id
    rw [abs_mul,abs_mul,abs_of_nonneg ((sq_nonneg _).trans lo)] at mag
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<8)] at mag
    linarith only [mul_le_mul_of_nonneg_left lo (abs_nonneg L),va,mag]
  have main : θ*M^2*|L|≤4*(k:ℝ)^3 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos up)).mp
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0≤θ*M^2 by positivity),
      mul_le_mul_of_nonneg_right h4 up.le,derr]
  have hctrl : θ*|L| * h^2≤4*(k:ℝ)^3 := by
    have z := mul_le_mul_of_nonneg_left mh (mul_nonneg θp.le (abs_nonneg L))
    nlinarith only [z,main]
  have m2 : 1≤M^2 := by nlinarith only [sq_nonneg (M-1),m1]
  have plain : θ*|L|≤4*(k:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left m2 (mul_nonneg θp.le (abs_nonneg L)),main]
  have labs : |L|≤4*(k:ℝ)^3 := by
    linarith only [mul_le_mul_of_nonneg_right one (abs_nonneg L),plain]
  have cub : θ*|L|^3≤64*(k:ℝ)^9 := by
    have c := mul_le_mul plain (pow_le_pow_left₀ (abs_nonneg L) labs 2) (sq_nonneg |L|)
      (show 0≤4*(k:ℝ)^3 by positivity)
    nlinarith only [c]
  have wabs : t*|W|≤L^2+h^2 := by
    rw [←abs_of_pos tp,←abs_mul,productE]
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg h,sq_nonneg L]
  have sw : S*|W|≤6*(L^2+h^2) := by
    have e : S≤6*t := by linarith only [su,leg]
    linarith only [mul_le_mul_of_nonneg_right e (abs_nonneg W),wabs]
  have out := mul_le_mul_of_nonneg_left sw (mul_nonneg θp.le (abs_nonneg L))
  have k9 := pow_le_pow_right₀ K (show 3≤9 by decide)
  rw [← sq_abs L] at out
  constructor
  · change θ*(1+(v:ℝ)-u)^2*|L|≤_
    convert main using 1 <;> dsimp [M,h] <;> ring
  · change θ*|S| * |L| * |W|≤_
    rw [abs_of_pos (add_pos up (up.trans_le uv))]
    change θ*S*|L| * |W|≤_
    linarith only [out,cub,hctrl,k9,pow_pos kp 9]

/-- If S,r,pq share a factor, the normalized squared cycle separation has
denominator dividing k. The full sextuple may still have gcd one. -/
theorem reduced_gap {k u v p q r g S R X : ℤ} (st : Scores k u v p q r)
    (sum : u+v=g*S) (rr : r=g*R) (xx : p*q=g*X) :
    k*(v-u)^2=g^2*(k*S^2-4*X*R) := by
  have prod := st.prod
  rw [rr,xx] at prod
  linear_combination k*(u+v+g*S)*sum-4*prod

#print axioms reduced_gap

#print axioms identities
#print axioms product_bound
end OMA.SemiMagicCubes.WholeSquareBalancedApprox
