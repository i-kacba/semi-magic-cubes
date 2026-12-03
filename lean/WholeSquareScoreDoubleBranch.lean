import WholeSquareBalancedReduced
import WholeSquareBalancedPrimitive
import WholeSquareHesseCuspMarked

/-! Simultaneous quadratic branches and the height of every transversal chart. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreDoubleBranch
open WholeSquareBalancedReduced (delta)

def evenDisc (k Q R X : ℤ) := k*(k*Q^2-4*X*R)
def traceNum (k Q R X g : ℤ) := k^4+delta k Q R X*g^3
def oddDisc (k Q R X g : ℤ) := (traceNum k Q R X g)^2-4*k^2*(g*X)^3
def compNum (k Q R X : ℤ) := X^3-k^2*delta k Q R X

structure Chart (k u v p q r g Q R X : ℤ) : Prop where
  prod : k*u*v=p*q*r
  cubes : k^3+u^3+v^3=p^3+q^3+r^3
  sum : u+v=g*Q
  rr : r=g*R
  xx : p*q=g*X

theorem traces {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X) :
    k*u*v=g^2*X*R ∧ delta k Q R X*g^3=k*(p^3+q^3-k^3) := by
  constructor
  · rw [w.prod,w.xx,w.rr]; ring
  · calc _ = k*((g*Q)^3-(g*R)^3)-3*(g*Q)*(g*X)*(g*R) := by unfold delta; ring
         _ = _ := by rw [←w.sum,←w.rr,←w.xx,show 3*(u+v)*(p*q)*r=3*(u+v)*(p*q*r) by ring,←w.prod]
                     linear_combination k*w.cubes

theorem branches {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X) :
    (k*(v-u))^2=g^2*evenDisc k Q R X ∧ (k*(q^3-p^3))^2=oddDisc k Q R X g := by
  obtain ⟨prod,trace⟩ := traces w
  constructor
  · unfold evenDisc
    linear_combination k^2*(u+v+g*Q)*w.sum-4*k*prod
  · have e : traceNum k Q R X g=k*(p^3+q^3) := by unfold traceNum; linear_combination trace
    rw [oddDisc,e,←w.xx]; ring

theorem odd_pair_discriminant {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X) :
    (p+q)^3-3*g*X*(p+q)=p^3+q^3 ∧
    oddDisc k Q R X g=k^2*((p+q)^2-4*g*X)*((p+q)^2-g*X)^2 := by
  obtain ⟨_,e⟩ := branches w
  rw [←e]
  rw [show 3*g*X=3*(g*X) by ring, show 4*g*X=4*(g*X) by ring,←w.xx]
  constructor <;> ring

theorem integral_branches {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X)
    (gn : g≠0) : ∃ d y : ℤ, k*(v-u)=g*d ∧ d^2=evenDisc k Q R X ∧
      y=k*(q^3-p^3) ∧ y^2=oddDisc k Q R X g := by
  obtain ⟨ev,od⟩ := branches w
  obtain ⟨d,hd⟩ : g ∣ k*(v-u) := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,ev⟩
  refine ⟨d,_,hd,?_,rfl,od⟩
  rw [hd,mul_pow] at ev
  exact mul_left_cancel₀ (pow_ne_zero 2 gn) ev

theorem nine_product (a b c d e f h i z : ℤ) :
    (a*e*z)*(b*f*h)*(c*d*i)=(a*b*c)*(d*e*f)*(h*i*z) ∧
    (b*d*z)*(a*f*i)*(c*e*h)=(a*b*c)*(d*e*f)*(h*i*z) := by
  constructor <;> ring

#print axioms odd_pair_discriminant
#print axioms integral_branches
#print axioms nine_product

/-- Positive odd trace chooses the correct sign after the two quadratic tests.
The input p,q are integers, including the cube extraction and divisibility. -/
theorem reconstruct {k u v p q r g Q R X : ℤ} (kp : 0<k) (pp : 0<p) (qp : 0<q)
    (su : u+v=g*Q) (rr : r=g*R) (xx : p*q=g*X)
    (ev : (k*(v-u))^2=g^2*evenDisc k Q R X)
    (od : (k*(q^3-p^3))^2=oddDisc k Q R X g) (positive : 0<traceNum k Q R X g) :
    Chart k u v p q r g Q R X := by
  have prod : k*u*v=g^2*X*R := by
    apply mul_left_cancel₀ (show 4*k≠0 by positivity)
    dsimp only [evenDisc] at ev
    linear_combination k^2*(u+v+g*Q)*su-ev
  have e : (k*(p^3+q^3))^2=(traceNum k Q R X g)^2 := by
    rw [oddDisc,←xx] at od
    linear_combination od
  have tr := (sq_eq_sq₀ (mul_pos kp (add_pos (pow_pos pp 3) (pow_pos qp 3))).le positive.le).mp e
  have raw : k*u*v=p*q*r := by rw [prod,xx,rr]; ring
  refine ⟨raw,?_,su,rr,xx⟩
  apply mul_left_cancel₀ kp.ne'
  dsimp only [traceNum,delta] at tr
  rw [rr]
  linear_combination -tr+k*(u^2+2*u*v+v^2+g*Q*(u+v)+(g*Q)^2)*su -
    3*(u+v)*prod - 3*g^2*X*R*su

theorem branch_degeneracy (k Q R X : ℤ) :
    (2*k^4*delta k Q R X-4*k^2*X^3)^2-4*(delta k Q R X)^2*k^8 =
      16*k^4*X^3*compNum k Q R X ∧
    compNum k Q R X=(X+k*R-k*Q)*(X^2+(k*R)^2+(k*Q)^2-X*k*R+X*k*Q+k^2*R*Q) := by
  constructor <;> unfold compNum <;> unfold delta <;> ring

/-- The two pairs on one fixed genus-four curve, with common product ratios. -/
theorem same_complement {k u v p q r : ℚ} (nz : k*u*v*p*q*r≠0)
    (mul : k*u*v=p*q*r) (cub : k^3+u^3+v^3=p^3+q^3+r^3) :
    (1-(k/p)^3)*(1-(k/q)^3)=(1-(r/u)^3)*(1-(r/v)^3) := by
  have pn : p≠0 := by intro z; simp [z] at nz
  have qn : q≠0 := by intro z; simp [z] at nz
  have un : u≠0 := by intro z; simp [z] at nz
  have vn : v≠0 := by intro z; simp [z] at nz
  have e := congrArg (fun z : ℚ => z^3) mul
  field_simp [pn,qn,un,vn]
  linear_combination (p*q)^3*r^3*cub+(k^3-p^3-q^3)*e

theorem curve_pair {a b c d : ℚ} (ab : a*b≠0)
    (eq : (1-a^3)*(1-b^3)=(1-c^3)*(1-d^3)) :
    let u := d/(a*b)
    let v := c/(a*b)
    let p := 1/a
    let q := 1/b
    let r := c*d/(a*b)
    u*v=p*q*r ∧ 1+u^3+v^3=p^3+q^3+r^3 := by
  dsimp only
  constructor
  · field_simp [mul_ne_zero_iff.mp ab |>.1,mul_ne_zero_iff.mp ab |>.2]
  · field_simp [mul_ne_zero_iff.mp ab |>.1,mul_ne_zero_iff.mp ab |>.2]
    linear_combination eq

theorem join_divisor {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X) :
    (delta k Q R X*p^3-k*X^3)*q^3=k*X^3*(p^3-k^3) := by
  have h : delta k Q R X*(p*q)^3=k*X^3*(p^3+q^3-k^3) := by
    rw [w.xx,mul_pow]; linear_combination X^3*(traces w).2
  linear_combination h

theorem complementary_value {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X) :
    compNum k Q R X*(p*q)^3 = X^3*((p^3-k^3)*(q^3-k^3)) := by
  unfold compNum
  linear_combination -k^2*(join_divisor w)

/-- No ordering between parities is needed. Each choice of the two marked
scores gives an upper bound for the whole primitive sextuple. -/
theorem chart_height {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X)
    (kp : 0<k) (up : 0<u) (vp : 0<v) (pp : 0<p) (pq : p≤q) (rp : 0<r)
    (gp : 0<g) (different : k≠p) :
    g<2*k^3*Q^4 ∧ k+(u+v)<3*k^3*Q^5 ∧
    max (max p q) r ≤ k+(u+v) := by
  let D := delta k Q R X
  have qp := pp.trans_le pq
  have Xp : 0<X := pos_of_mul_pos_right (w.xx ▸ mul_pos pp qp) gp.le
  have Rp : 0<R := pos_of_mul_pos_right (w.rr ▸ rp) gp.le
  have Qp : 0<Q := pos_of_mul_pos_right (w.sum ▸ add_pos up vp) gp.le
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have f := join_divisor w
  change (D*p^3-k*X^3)*q^3=k*X^3*(p^3-k^3) at f
  have sp : 0<k*X^3 := mul_pos kp (pow_pos Xp 3)
  have ub : X≤k*Q^2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos gp)).mp
    have e := (traces w).1
    have e' := congrArg (fun z : ℤ => z^2) w.sum
    have h := mul_le_mul_of_nonneg_left (show 1≤R by omega) (mul_pos (sq_pos_of_pos gp) Xp).le
    nlinarith only [h,e,congrArg (fun z : ℤ => k*z) e',mul_pos kp (sq_pos_of_pos up),
      mul_pos kp (sq_pos_of_pos vp),mul_pos (mul_pos kp up) vp]
  have gcap : g<2*k^3*Q^4 := by
    rcases lt_or_gt_of_ne different with pk|pk
    · have hp : 0<p^3-k^3 := sub_pos.mpr (mono pk)
      have J : 0<D*p^3-k*X^3 := pos_of_mul_pos_left (f ▸ mul_pos sp hp) (pow_pos qp 3).le
      have Dp : 0<D := pos_of_mul_pos_left (by linarith only [J,sp] : 0<D*p^3) (pow_pos pp 3).le
      have ql := mul_le_mul_of_nonneg_right (show 1≤D*p^3-k*X^3 by omega) (pow_pos qp 3).le
      have p3 : p^3<2*k*X^3 := by
        apply (mul_lt_mul_iff_left₀ (pow_pos qp 3)).mp
        have d := mul_le_mul_of_nonneg_right (show 1≤D by omega) (mul_pos (pow_pos pp 3) (pow_pos qp 3)).le
        nlinarith only [d,f,mul_le_mul_of_nonneg_left (mono.monotone pq) sp.le,mul_pos sp (pow_pos kp 3)]
      have q3 : q^3<2*k^2*X^6 := by nlinarith only [ql,f,mul_lt_mul_of_pos_left p3 sp,mul_pos sp (pow_pos kp 3)]
      have g3 : g<2*k*X^2 := by
        apply (mul_lt_mul_iff_left₀ Xp).mp
        apply mono.lt_iff_lt.mp
        rw [←w.xx]
        nlinarith only [mul_lt_mul_of_pos_right p3 (pow_pos qp 3),
          mul_lt_mul_of_pos_left q3 (show 0<2*k*X^3 by positivity),pow_pos sp 3]
      have ub2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Xp.le ub 2) (show 0≤2*k by positivity)
      nlinarith only [g3,ub2]
    · have hp : 0<k^3-p^3 := sub_pos.mpr (mono pk)
      have f' : (k*X^3-D*p^3)*q^3=k*X^3*(k^3-p^3) := by linear_combination -f
      have J : 0<k*X^3-D*p^3 := pos_of_mul_pos_left (f' ▸ mul_pos sp hp) (pow_pos qp 3).le
      have ql := mul_le_mul_of_nonneg_right (show 1≤k*X^3-D*p^3 by omega) (pow_pos qp 3).le
      have q3 : q^3<k^4*X^3 := by nlinarith only [ql,f',mul_pos sp (pow_pos pp 3)]
      have k2 : k^4≤k^6 := pow_le_pow_right₀ (show 1≤k by omega) (by decide)
      have qc : q<k^2*X := mono.lt_iff_lt.mp (by nlinarith only [q3,mul_le_mul_of_nonneg_right k2 (pow_pos Xp 3).le])
      have g3 : g<k^3 := by
        apply (mul_lt_mul_iff_left₀ Xp).mp
        rw [←w.xx]
        nlinarith only [mul_lt_mul_of_pos_left qc pp,mul_lt_mul_of_pos_right pk (mul_pos (sq_pos_of_pos kp) Xp)]
      have q1 : 1≤Q^4 := by have z := pow_pos Qp 4; omega
      nlinarith only [g3,mul_le_mul_of_nonneg_left q1 (pow_pos kp 3).le,pow_pos kp 3]
  have kg : k≤k^3*Q^5 := by
    have k1 := pow_le_pow_right₀ (show 1≤k by omega) (show 1≤3 by decide)
    have q1 : 1≤Q^5 := by have z := pow_pos Qp 5; omega
    nlinarith only [k1,mul_le_mul_of_nonneg_left q1 (pow_pos kp 3).le]
  have sumc := mul_lt_mul_of_pos_right gcap Qp
  refine ⟨gcap,by rw [w.sum]; nlinarith only [sumc,kg],?_⟩
  have big : k^3+u^3+v^3 ≤ (k+(u+v))^3 := by
    nlinarith only [mul_nonneg kp.le (sq_nonneg u),mul_nonneg kp.le (sq_nonneg v),
      mul_nonneg up.le (sq_nonneg k),mul_nonneg vp.le (sq_nonneg k),
      mul_nonneg up.le (sq_nonneg v),mul_nonneg vp.le (sq_nonneg u),mul_pos (mul_pos kp up) vp]
  rw [max_eq_right pq]
  apply max_le <;> apply mono.le_iff_le.mp <;> linarith only [big,w.cubes,pow_pos pp 3,pow_pos qp 3,pow_pos rp 3]

theorem same_square_classes {k u v p q r : ℚ} (nz : k*u*v*p*q*r≠0) (prod : k*u*v=p*q*r) :
    ((u-v)^2/(u*v))*((p-q)^2/(p*q))=(k*r)*(((u-v)*(p-q))/(k*u*v))^2 := by
  have e : k*u*v≠0 := by intro h; simp [h] at nz
  have e' : p*q*r≠0 := prod ▸ e
  have pn : p≠0 := by intro h; simp [h] at e'
  have qn : q≠0 := by intro h; simp [h] at e'
  have kn : k≠0 := by intro h; simp [h] at e
  have un : u≠0 := by intro h; simp [h] at e
  have vn : v≠0 := by intro h; simp [h] at e
  field_simp [kn,pn,qn,un,vn]
  linear_combination (u-v)^2*(p-q)^2*prod

theorem control_scores {k p q : ℤ} (kp : 0<k) (lo : k<p) (pq : p≤q) (cap : q<2*k)
    (curve : p^3+q^3=9*k^3) : WholeSquareHesseCusp.Scores k (2*p) (2*q) p q (4*k) := by
  exact ⟨kp,lo,pq,by omega,by omega,by omega,by ring,by linear_combination 7*curve⟩

theorem control_mordell :
    (36:ℤ)^3-34992=(-108)^2 ∧ (252:ℤ)^3-34992=3996^2 ∧ (73:ℤ)^3-34992=(-595)^2 ∧
    (2:ℤ)*(-108)*(-18)=3*36^2 ∧ (3996-(-108):ℤ)=19*(252-36) ∧
    ¬(5:ℤ)∣27*(-34992)^2 := by norm_num

/-- Equal cycles make the matrix symmetric after multiplying column j by
the rational ratio d_j. -/
theorem symmetric_axes {x : Fin 3 → Fin 3 → ℚ} (non : ∀ i j,x i j≠0)
    (tie : x 0 1*x 1 2*x 2 0=x 0 2*x 1 0*x 2 1) :
    let d := fun i => x i 0/x 0 i
    ∀ i j,d j*x i j=d i*x j i := by
  dsimp only
  intro i j
  field_simp [non]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    first | ac_rfl | linear_combination tie | linear_combination -tie

/-- An exact nine-cell lift on the diagonal, with x00=1. -/
theorem physical_diagonal {x : Fin 3 → Fin 3 → ℚ} (pivot : x 0 0=1)
    (non : ∀ i j,x i j≠0) (first : x 1 0^3≠1)
    (add : ∀ i j,x i j^3=x i 0^3+x 0 j^3-1)
    (tie : x 0 1*x 1 2*x 2 0=x 0 2*x 1 0*x 2 1) :
    let d := fun i => x i 0/x 0 i
    let K := 1-(d 1^3-1)/(x 1 0^3-1)
    d 0=1 ∧ ∀ i j,(1-K)*(d j*x i j)^3=(d i*d j)^3-K := by
  let d := fun i => x i 0/x 0 i
  let K := 1-(d 1^3-1)/(x 1 0^3-1)
  have dn (i) : d i^3*x 0 i^3=x i 0^3 := by dsimp [d]; field_simp [non]
  have sym := symmetric_axes non tie
  have axes (i) : (1-K)*(x i 0^3-1)=d i^3-1 := by
    have e := congrArg (fun z : ℚ => z^3) (sym i 1)
    change (d 1*x i 1)^3=(d i*x 1 i)^3 at e
    rw [mul_pow,mul_pow,add i 1,add 1 i] at e
    dsimp [K]
    field_simp [sub_ne_zero.mpr first]
    linear_combination e-dn 1+dn i
  refine ⟨by simp [pivot],fun i j => ?_⟩
  change (1-K)*(d j*x i j)^3=(d i*d j)^3-K
  linear_combination (1-K)*d j^3*add i j+d j^3*axes i+(1-K)*dn j+axes j

theorem physical_converse {K : ℚ} (kn : K≠1) {d : Fin 3 → ℚ} (dn : ∀ j,d j≠0)
    {x : Fin 3 → Fin 3 → ℚ} (cells : ∀ i j,(1-K)*(d j*x i j)^3=(d i*d j)^3-K) :
    (∀ i j,x i j^3+x 0 0^3=x i 0^3+x 0 j^3) ∧
    x 0 1*x 1 2*x 2 0=x 0 2*x 1 0*x 2 1 := by
  have n : 1-K≠0 := sub_ne_zero.mpr kn.symm
  have val (i j) : (1-K)*x i j^3=d i^3-K/d j^3 := by
    field_simp [dn]
    linear_combination cells i j
  have sym (i j) : d j*x i j=d i*x j i := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    apply mul_left_cancel₀ n
    linear_combination cells i j-cells j i
  constructor
  · intro i j; apply mul_left_cancel₀ n
    linear_combination val i j+val 0 0-val i 0-val 0 j
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (dn 0) (dn 1)) (dn 2))
    calc _ = (d 1*x 0 1)*(d 2*x 1 2)*(d 0*x 2 0) := by ring
         _ = _ := by rw [sym 0 1,sym 1 2,sym 2 0]; ring

def sym2 (a b c : ℤ) := a*b+b*c+c*a
def invariant (k u v p q r : ℤ) := sym2 (k^3) (u^3) (v^3)-sym2 (p^3) (q^3) (r^3)

theorem invariant_at_pivot {k u v p q r : ℤ} (prod : k*u*v=p*q*r)
    (cube : k^3+u^3+v^3=p^3+q^3+r^3) :
    k^3*invariant k u v p q r=(p^3-k^3)*(q^3-k^3)*(r^3-k^3) := by
  dsimp [invariant,sym2]
  linear_combination k^6*cube+congrArg (fun z : ℤ => z^3) prod

theorem odd_pivot {k u v p q r : ℤ} (prod : k*u*v=p*q*r)
    (cube : k^3+u^3+v^3=p^3+q^3+r^3) :
    r^3*invariant k u v p q r=(r^3-k^3)*(r^3-u^3)*(r^3-v^3) := by
  dsimp [invariant,sym2]
  linear_combination r^6*cube+congrArg (fun z : ℤ => z^3) prod

theorem physical_marker_class {s k u I K t : ℚ} (sn : s≠0)
    (tie : s^3*I=(s^3-k^3)*(s^3-u^3)^2) (mark : s^3*(1-K*t^2)=k^3) :
    I=K*(t*(s^3-u^3))^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 3 sn)
  linear_combination tie+(s^3-u^3)^2*mark

theorem quartic_twist {x D e h : ℚ} (hn : h≠0)
    (eq : x^3*(D*e^2)=(x^3-1)*h^2) : D*(e*x^2/h)^2=x*(x^3-1) := by
  rw [div_pow,←mul_div_assoc]
  apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
  linear_combination x*eq

#print axioms odd_pivot
#print axioms physical_marker_class
#print axioms quartic_twist

theorem invariant_chart {k u v p q r g Q R X : ℤ} (w : Chart k u v p q r g Q R X)
    (xn : X≠0) : k^3*invariant k u v p q r=(g^3*R^3-k^3)*g^3*compNum k Q R X := by
  have ec := complementary_value w
  rw [w.xx,mul_pow] at ec
  have ee : g^3*compNum k Q R X=(p^3-k^3)*(q^3-k^3) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 xn); linear_combination ec
  rw [invariant_at_pivot w.prod w.cubes,←ee,w.rr]; ring

/-- Polynomial Cauchy determinant identity in the cubed physical entries.
The six E/O arguments below are the products of three cube values. -/
theorem axial_vandermonde (z h j v w : ℤ) :
    let a := z*(z+v+h)*(z+w+j)
    let b := (z+h)*(z+v+j)*(z+w)
    let c := (z+j)*(z+v)*(z+w+h)
    let p := (z+h)*(z+v)*(z+w+j)
    let q := z*(z+v+j)*(z+w+h)
    let r := (z+j)*(z+v+h)*(z+w)
    sym2 a b c-sym2 p q r=h*j*(j-h)*v*w*(w-v) := by
  dsimp [sym2]; ring

theorem invariant_scale (s k u v p q r : ℤ) :
    invariant (s*k) (s*u) (s*v) (s*p) (s*q) (s*r)=s^6*invariant k u v p q r := by
  dsimp [invariant,sym2]; ring

theorem intrinsic_height {k u v p q r : ℤ} (st : WholeSquareHesseCusp.Scores k u v p q r) :
    27*r^3<4*invariant k u v p q r ∧ invariant k u v p q r<r^6 := by
  let I := invariant k u v p q r
  have f := invariant_at_pivot st.prod st.cubes
  change k^3*I=(p^3-k^3)*(q^3-k^3)*(r^3-k^3) at f
  have kp := st.kp
  have pk := st.kp'
  have pp := kp.trans pk
  have pq := st.pq
  have qu := st.qu
  have uv := st.uv
  have vr := st.vr
  have qr := (qu.trans_le uv).trans vr
  have rp := (pp.trans_le pq).trans qr
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have step (x : ℤ) (xx : k<x) : 3*k^2<x^3-k^3 := by
    have low := mono.monotone (show k+1≤x by omega)
    nlinarith only [low,kp]
  have sk := sq_pos_of_pos kp
  have e1 := step p pk
  have e2 := step q (pk.trans_le pq)
  have e3 := step r ((pk.trans_le pq).trans qr)
  have k3 := pow_pos kp 3
  have a := mul_lt_mul_of_pos_right e1 (show 0<q^3-k^3 by linarith only [e2,sk])
  have b := mul_lt_mul_of_pos_left e2 (show 0<3*k^2 by positivity)
  have ab : 9*k^4<(p^3-k^3)*(q^3-k^3) := by nlinarith only [a,b]
  have ab3 := mul_lt_mul_of_pos_right ab (show 0<r^3-k^3 by linarith only [e3,sk])
  have cap : 9*k*(r^3-k^3)<I := by
    apply (mul_lt_mul_iff_left₀ k3).mp; nlinarith only [ab3,f]
  have cap2 : 27*k^3<I := by nlinarith only [cap,mul_lt_mul_of_pos_left e3 kp]
  have minK : 1≤k := by omega
  have c := mul_le_mul_of_nonneg_right minK (show 0≤r^3-k^3 by linarith [e3,sk])
  refine ⟨by linarith only [c,cap,cap2],?_⟩
  apply (mul_lt_mul_iff_left₀ k3).mp
  have p1 := sub_lt_self (p^3) k3
  have q1 := sub_lt_self (q^3) k3
  have r1 := sub_lt_self (r^3) k3
  have h2 := mul_lt_mul_of_pos_right p1 (show 0<q^3-k^3 by linarith only [e2,sk])
  have h3 := mul_lt_mul_of_pos_left q1 (pow_pos pp 3)
  have h4 := mul_lt_mul_of_pos_right (h2.trans h3) (show 0<r^3-k^3 by linarith only [e3,sk])
  have h5 := mul_lt_mul_of_pos_left r1 (mul_pos (pow_pos pp 3) (pow_pos (pp.trans_le pq) 3))
  have ur : u<r := uv.trans_lt vr
  have h6 := mul_lt_mul_of_pos_right (mono ur) (pow_pos ((pp.trans_le pq).trans qu |>.trans_le uv) 3)
  have h7 := mul_lt_mul_of_pos_left (mono vr) (pow_pos rp 3)
  have m := congrArg (fun t : ℤ => t^3) st.prod
  nlinarith only [h4,h5,m,mul_lt_mul_of_pos_left (h6.trans h7) k3,f]

def pairs (C : ℚ) : Set (ℚ × ℚ) := {y | (1-y.1^3)*(1-y.2^3)=C}
def unmark (a b : ℚ × ℚ) : Fin 5 → ℚ :=
  ![b.2/(a.1*a.2), b.1/(a.1*a.2), 1/a.1, 1/a.2, b.1*b.2/(a.1*a.2)]

theorem unmark_ratios {k u v p q r : ℚ} (non : k*u*v*p*q*r≠0) (prod : k*u*v=p*q*r) :
    unmark (k/p,k/q) (r/u,r/v)=![u/k,v/k,p/k,q/k,r/k] := by
  have n (a b : ℚ) (h : a*b≠0) := mul_ne_zero_iff.mp h
  obtain ⟨n5,rn⟩ := n _ _ non
  obtain ⟨n4,qn⟩ := n _ _ n5
  obtain ⟨n3,pn⟩ := n _ _ n4
  obtain ⟨n2,vn⟩ := n _ _ n3
  obtain ⟨kn,un⟩ := n _ _ n2
  funext i; fin_cases i <;> dsimp [unmark] <;> field_simp [kn,pn,qn,un,vn,rn] <;>
    linear_combination -prod

/-- Fixed-complement Faltings input: the single curve of genus four.
All four coordinates may have arbitrary rational denominators. -/
theorem finite_complement_menu {V : Set ℚ} (fin : V.Finite) (genus4 : ∀ c∈V,(pairs c).Finite) :
    {f : Fin 5 → ℚ | ∃ k u v p q r : ℚ, k*u*v*p*q*r≠0 ∧ k*u*v=p*q*r ∧
      k^3+u^3+v^3=p^3+q^3+r^3 ∧ (1-(k/p)^3)*(1-(k/q)^3)∈V ∧
      f=![u/k,v/k,p/k,q/k,r/k]}.Finite := by
  let menu (c : ℚ) := (fun z : (ℚ × ℚ) × (ℚ × ℚ) => unmark z.1 z.2) '' (pairs c ×ˢ pairs c)
  apply (fin.biUnion (fun c h => (show (menu c).Finite from ((genus4 c h).prod (genus4 c h)).image _))).subset
  rintro f ⟨k,u,v,p,q,r,nz,pr,cu,ce,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨_,ce,⟨((k/p,k/q),(r/u,r/v)),⟨rfl,?_⟩,unmark_ratios nz pr⟩⟩
  exact (same_complement nz pr cu).symm

def diagPoints (K : ℚ) : Set ℚ := {t | ∃ y : ℚ,(1-K)*y^3=t^6-K}

theorem finite_marked_diagonal {K : ℚ} (kn : K≠1) (genus4 : (diagPoints K).Finite) :
    {x : Fin 3 → Fin 3 → ℚ | ∃ d : Fin 3 → ℚ, (∀ j,d j≠0) ∧
      ∀ i j,(1-K)*(d j*x i j)^3=(d i*d j)^3-K}.Finite := by
  let menus := {d : Fin 3 → ℚ | ∀ i,d i∈diagPoints K}
  have fm : menus.Finite := Set.Finite.pi' (fun _ => genus4)
  let fibre (d : Fin 3 → ℚ) := {x : Fin 3 → Fin 3 → ℚ | (∀ j,d j≠0) ∧
      ∀ i j,(1-K)*(d j*x i j)^3=(d i*d j)^3-K}
  have num (d) : (fibre d).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext i j
    apply mul_left_cancel₀ (hx.1 j)
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    apply mul_left_cancel₀ (sub_ne_zero.mpr kn.symm)
    exact (hx.2 i j).trans (hy.2 i j).symm
  apply (fm.biUnion (fun d _ => num d)).subset
  rintro x ⟨d,dn,c⟩
  refine Set.mem_iUnion₂.mpr ⟨d,fun i => ⟨d i*x i i,?_⟩,dn,c⟩
  linear_combination c i i

theorem fourth_diagonal {k u p q r : ℚ} (nz : k*u*u*p*q*r≠0) (prod : k*u*u=p*q*r)
    (cube : k^3+u^3+u^3=p^3+q^3+r^3) :
    1-(1-(k/p)^3)*(1-(k/q)^3)=(r/u)^3*(2-(r/u)^3) := by
  rw [same_complement nz prod cube]; ring

theorem diagonal_defect {k u p q r a b h : ℤ} (cube : k^3+u^3+u^3=p^3+q^3+r^3)
    (uu : u=h*b) (rr : r=h*a) : h^3*(2*b^3-a^3)=p^3+q^3-k^3 := by
  rw [uu,rr] at cube
  linear_combination cube

/-- A finite list of reduced slopes from the generalized Fermat input
gives a finite menu for the complementary genus-four curve. -/
theorem finite_diagonal_defect {D : Set (ℤ × ℤ)} (dg : D.Finite)
    (hf : ∀ t∈D, (pairs ((1-((t.1:ℚ)/(t.2:ℚ))^3)^2)).Finite) :
    {f : Fin 5 → ℚ | ∃ k u p q r : ℚ, k*u*u*p*q*r≠0 ∧ k*u*u=p*q*r ∧
      k^3+u^3+u^3=p^3+q^3+r^3 ∧ (∃ t∈D, r/u=(t.1:ℚ)/(t.2:ℚ)) ∧
      f=![u/k,u/k,p/k,q/k,r/k]}.Finite := by
  let c := fun t : ℤ × ℤ => (1-((t.1:ℚ)/(t.2:ℚ))^3)^2
  have hh : ∀ x∈c '' D, (pairs x).Finite := by
    rintro _ ⟨t,ht,rfl⟩; exact hf t ht
  apply (finite_complement_menu (dg.image c) hh).subset
  rintro f ⟨k,u,p,q,r,nz,pr,cu,⟨t,ht,ratio⟩,eq⟩
  refine ⟨k,u,u,p,q,r,nz,pr,cu,⟨t,ht,?_⟩,eq⟩
  dsimp only [c]
  rw [same_complement nz pr cu,ratio,pow_two]

#print axioms diagonal_defect
#print axioms finite_diagonal_defect

/-- Unit nine-root diagonal model at inert rational primes. The right
side has the same depth as h when the indicated factors are units. -/
theorem local_diagonal (h : ℚ) (den : 3+10*h≠0) :
    let s := 9/5+h
    let z := (3-s)/(2*s-3)
    z*(2-z)=h*25*(6-5*h)/(3+10*h)^2 := by
  dsimp only
  have n : 2*(9/5+h)-3≠0 := by intro e; apply den; linarith
  let b := 3+10*h
  have z : (3-(9/5+h))/(2*(9/5+h)-3)=(6-5*h)/b :=
    (div_eq_div_iff n den).mpr (by ring)
  rw [z]
  have z' : 2-(6-5*h)/b=25*h/b := by
    apply (eq_div_iff den).mpr
    rw [sub_mul,div_mul_cancel₀ _ den]
    ring
  rw [z',div_mul_div_comm]
  change ((6-5*h)*(25*h))/(b*b)=h*25*(6-5*h)/b^2
  ring

/-- The diagonal marker and its inverse are trapped by the outer rectangle. -/
theorem marker_trap {x y : ℚ} (xp : 0<x) (yp : 0<y) (xh : x<1) (yh : y<1) :
    x*y<x/y ∧ x/y<1/(x*y) ∧ |x/y-1|<(1-x*y)/(x*y) := by
  have lp := mul_pos xp yp
  have ys : y*y<1 := (mul_lt_mul_of_pos_left yh yp).trans (by simpa using yh)
  have xs : x*x<1 := (mul_lt_mul_of_pos_left xh xp).trans (by simpa using xh)
  have lo : x*y<x/y := by
    apply (lt_div_iff₀ yp).mpr
    nlinarith only [mul_lt_mul_of_pos_left ys xp]
  have hi : x/y<1/(x*y) := by
    rw [div_lt_div_iff₀ yp lp]
    nlinarith only [mul_lt_mul_of_pos_right xs yp]
  refine ⟨lo,hi,abs_lt.mpr ⟨?_,?_⟩⟩
  · have e := sq_nonneg (1-x*y)
    have f : -( (1-x*y)/(x*y)) ≤ x*y-1 := by
      rw [neg_div',div_le_iff₀ lp]; nlinarith only [e]
    linarith only [f,lo]
  · have e : 1/(x*y)-1=(1-x*y)/(x*y) := by field_simp
    linarith only [e,hi]

/-- Inner gap after measuring the same diagonal marker at two corners.
a,m,M denote cubed root heights, s a cubed score and d the outer score gap. -/
theorem inner_gap {a m M s d k : ℚ} (ap : 0<a) (mp : 0 < m) (Mp : 0 < M)
    (dp : 0<d)
    (close : a*(1/m-1/M)<k/d) (size : m*k≤2*a*s) :
    d*(1-m/M)<2*s := by
  have e := (lt_div_iff₀ dp).mp close
  have f := mul_lt_mul_of_pos_right e mp
  have id : a*(1/m-1/M)*d*m=a*(d*(1-m/M)) := by field_simp [mp.ne',Mp.ne']
  rw [id] at f
  apply (mul_lt_mul_iff_right₀ ap).mp
  nlinarith only [f,size]

/-- A positive-rank control after prescribing the two cycle multipliers. -/
theorem moving_control {m k p q : ℤ} (kp : 0<k) (lo : k<p) (pq : p≤q)
    (up : q < m*p) (cross : m*p≤2*q) (cap : q < m*k)
    (curve : (m^3-1)*p^3+7*q^3=(8*m^3-1)*k^3) :
    WholeSquareHesseCusp.Scores k (m*p) (2*q) p q (2*m*k) :=
  ⟨kp,lo,pq,up,cross,by linarith,by ring,by linear_combination curve⟩

#print axioms marker_trap
#print axioms inner_gap
#print axioms moving_control

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalFibres (content quadHeight computed_budget)
open WholeSquareBalancedPrimitive (common residual width_factor)
open WholeSquareTransversalWidths (sharedProduct)

theorem physical_budget {grid : Grid ℤ} (hg : grid∈candidates) (σ : Equiv.Perm (Fin 3)) :
    ((sharedProduct hg.1).natAbs:ℤ)*residual grid*(transProd grid σ/(common grid:ℤ))*grid 2 2 ≤
      (quadHeight grid:ℤ)^2 := by
  obtain ⟨cp,b⟩ := computed_budget hg
  have e : (common grid:ℤ) ∣ transProd grid σ := Int.ofNat_dvd_left.mpr
    (Finset.gcd_dvd (Finset.mem_univ σ))
  have raw := Int.mul_ediv_cancel' e
  have scale : (common grid:ℤ)=(content grid:ℤ)^2*(sharedProduct hg.1).natAbs*residual grid := by
    exact_mod_cast width_factor hg
  nth_rw 1 [scale] at raw
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos cp)).mp
  have h := (transversal_times_cell hg.1.2.1 b σ 2 2).2
  nlinarith only [h,congrArg (fun z : ℤ => z*grid 2 2) raw,scale]

def disc (S B T : ℤ) := S^2*B^2-4*B^3-4*S^3*T-27*T^2+18*S*B*T

theorem discriminant_step (S B V T : ℤ) : disc S B T-disc S V T=
    (B-V)*(S^2*(B+V)-4*(B^2+B*V+V^2)+18*S*T) := by unfold disc; ring

theorem root_discriminant (a b c : ℤ) :
    disc (a+b+c) (sym2 a b c) (a*b*c)=((a-b)*(b-c)*(c-a))^2 := by
  dsimp [disc,sym2]; ring

theorem coincident_discriminant (a b I : ℤ) :
    disc (a+2*b) (2*a*b+b^2-I) (a*b^2)=
      I*(4*b*(b-a)^3+(a^2-20*a*b-8*b^2)*I+4*I^2) := by
  dsimp [disc]; ring

#print axioms root_discriminant
#print axioms coincident_discriminant
#print axioms unmark_ratios
#print axioms finite_complement_menu
#print axioms finite_marked_diagonal
#print axioms fourth_diagonal
#print axioms local_diagonal
#print axioms physical_budget
#print axioms discriminant_step

#print axioms invariant_at_pivot
#print axioms invariant_chart
#print axioms axial_vandermonde
#print axioms invariant_scale
#print axioms intrinsic_height

#print axioms symmetric_axes
#print axioms physical_diagonal
#print axioms physical_converse
#print axioms chart_height
#print axioms same_square_classes
#print axioms control_scores
#print axioms control_mordell

#print axioms traces
#print axioms branches
#print axioms reconstruct
#print axioms branch_degeneracy
#print axioms same_complement
#print axioms curve_pair
#print axioms join_divisor
#print axioms complementary_value
end OMA.SemiMagicCubes.WholeSquareScoreDoubleBranch
