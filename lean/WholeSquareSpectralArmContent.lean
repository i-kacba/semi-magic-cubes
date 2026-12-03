import WholeSquareArmDeterminant
import WholeSquareCyclicGrowth

/-! Common content of the four physical arms in the two spectral quotients. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralArmContent

open ResearchClaims WholeSquarePhysicalTransversalBridge WholeSquareArmDeterminant
open WholeSquareProjectiveTransversalGrowth
open WholeSquareSexticHeightFloor (smallerArm largerArm lowerMiddle arm_interval)

abbrev x := WholeSquareCyclicGrowth.x
abbrev y := WholeSquareCyclicGrowth.y
abbrev z := WholeSquareCyclicGrowth.z

def leftGap (g : Grid ℤ) := b g^3-a g^3
def downGap (g : Grid ℤ) := c g^3-a g^3
def farFactors (g : Grid ℤ) :=
  (Z g^3-i g^3)*(Z g^3-f g^3)*(Z g^3-h g^3)*(Z g^3-e g^3)

def xDiff (g : Grid ℤ) := z g^3-x g^3
def yDiff (g : Grid ℤ) := z g^3-y g^3
def fraction (g : Grid ℤ) (m : ℤ) : ℚ := 4*(SixGaps.gapProduct g:ℚ)/(m:ℚ)^2

private theorem cube : StrictMono (fun t : ℤ => t^3) :=
  Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)

theorem gap_factors {g : Grid ℤ} (hg : SortedRootGrid g) :
    SixGaps.gapProduct g = leftGap g * downGap g * farFactors g := by
  obtain ⟨_,_,_,v,w⟩ := physical_cubes hg
  rw [WholeSquareGapUpperProduct.delta_eq_far_chords hg]
  change ((f g^3-e g^3)*(Z g^3-e g^3)*(Z g^3-f g^3))*
    ((i g^3-h g^3)*(Z g^3-h g^3)*(Z g^3-i g^3)) = _
  rw [v,w]
  unfold leftGap downGap farFactors
  ring

theorem physical_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    let P := leftGap g
    let R := downGap g
    let u := Z g^3-i g^3
    let v := Z g^3-f g^3
    xDiff g = d g^3*u*v+b g^3*P*v+c g^3*R*u ∧
    yDiff g = (P+R)*u*v+d g^3*(R*u+P*v+P*R) := by
  obtain ⟨low,up,out,ver,hor⟩ := physical_cubes hg
  have ee : e g^3=b g^3+(Z g^3-i g^3) := by linear_combination -up-ver+low
  have hh : h g^3=c g^3+(Z g^3-f g^3) := by linear_combination -up-hor+low
  constructor
  · unfold xDiff x z WholeSquareCyclicGrowth.x WholeSquareCyclicGrowth.z leftGap downGap
    simp only [mul_pow]
    rw [ee,hh]
    linear_combination (g 0 1^3*g 1 0^3)*up
      + (g 0 1^3*(Z g^3-g 1 2^3)+g 1 0^3*(Z g^3-g 2 1^3))*low
  · unfold yDiff y z WholeSquareCyclicGrowth.y WholeSquareCyclicGrowth.z leftGap downGap
    simp only [mul_pow]
    rw [ee,hh]
    linear_combination
      ((Z g^3-i g^3)*(Z g^3-f g^3)-d g^3*a g^3)*low
      + a g^3*(Z g^3+d g^3)*up

private theorem coprime_of_nat_prime {A B : ℤ} (ha : A ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) : IsCoprime A B := by
  apply isCoprime_of_prime_dvd (fun h => ha h.1)
  intro p hp hpa hpb
  exact h p.natAbs (Int.prime_iff_natAbs_prime.mp hp)
    ⟨Int.natAbs_dvd.mpr hpa, Int.natAbs_dvd.mpr hpb⟩

private theorem coprime_sub {W A B : ℤ} (dv : W ∣ A)
    (c : IsCoprime W B) : IsCoprime W (A-B) := by
  obtain ⟨p,q,h⟩ := c
  obtain ⟨s,e⟩ := dv
  exact ⟨p+q*s,-q,by linear_combination h-q*e⟩

private theorem cast_eq_cross {C : ℚ} {n m : ℤ} (eq : C=(n:ℚ)/m) (mn : m≠0) :
    n*(C.den:ℤ)=C.num*m := by
  have m0 : (m:ℚ)≠0 := by exact_mod_cast mn
  have e := (eq_div_iff m0).mp eq
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←e]
  calc
    C*m*C.den = C*C.den*m := by ring
    _ = _ := by rw [Rat.mul_den_eq_num]

private theorem den_gt_num {C : ℚ} (cp : 0<C) (cl : C<1) :
    0<C.num ∧ C.num < (C.den:ℤ) := by
  have p : 0<(C.den:ℚ) := by exact_mod_cast C.den_pos
  have u := mul_pos cp p
  have v := mul_lt_mul_of_pos_right cl p
  rw [Rat.mul_den_eq_num] at u v
  exact ⟨by exact_mod_cast u, by exact_mod_cast (one_mul (C.den:ℚ) ▸ v)⟩

private theorem shared_units {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {W : ℤ} (wp : 0<W)
    (qu : W ∣ pairScale (f g) (i g)) (ql : W ∣ pairScale (e g) (h g)) :
    W ∣ f g ∧ W ∣ i g ∧ W ∣ e g ∧ W ∣ h g ∧ IsCoprime W (xDiff g) ∧
      IsCoprime W (farFactors g) := by
  have fd := qu.trans (Int.gcd_dvd_left (f g) (i g))
  have id := qu.trans (Int.gcd_dvd_right (f g) (i g))
  have ed := ql.trans (Int.gcd_dvd_left (e g) (h g))
  have hd := ql.trans (Int.gcd_dvd_right (e g) (h g))
  have cz : IsCoprime W (Z g) := by
    apply coprime_of_nat_prime wp.ne'
    intro p pp h
    exact primitive_approximation_vector hg prim p pp ⟨h.2,h.1.trans qu,h.1.trans ql⟩
  have powdiv {n : ℤ} (q : W ∣ n) : W ∣ n^3 :=
    q.trans (dvd_pow_self _ (by decide : 3≠0))
  have zgaps {n : ℤ} (q : W ∣ n) : IsCoprime W (Z g^3-n^3) := by
    obtain ⟨p,r,rel⟩ := coprime_sub (powdiv q) (cz.pow_right (n:=3))
    exact ⟨p,-r,by linear_combination rel⟩
  obtain ⟨_,_,ou,ver,hor⟩ := physical_cubes hg
  have ca : IsCoprime W (a g) := by
    have c3 : IsCoprime W (a g^3) := by
      rw [show a g^3=e g^3+h g^3-Z g^3 by linear_combination ou]
      exact coprime_sub (dvd_add (powdiv ed) (powdiv hd)) cz.pow_right
    exact c3.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 3≠0))
  have cb : IsCoprime W (b g) := by
    apply coprime_of_nat_prime wp.ne'
    intro p pp both
    have dv : (p:ℤ) ∣ a g^3 := by
      rw [show a g^3=b g^3-(i g^3-h g^3) by linear_combination hor]
      exact dvd_sub (both.2.trans (dvd_pow_self _ (by decide : 3≠0)))
        (dvd_sub (both.1.trans (powdiv id)) (both.1.trans (powdiv hd)))
    let pr := Nat.prime_iff_prime_int.mp pp
    exact pr.not_isUnit (ca.isUnit_of_dvd' both.1 (pr.dvd_of_dvd_pow dv))
  have cc : IsCoprime W (c g) := by
    apply coprime_of_nat_prime wp.ne'
    intro p pp both
    have dv : (p:ℤ) ∣ a g^3 := by
      rw [show a g^3=c g^3-(f g^3-e g^3) by linear_combination ver]
      exact dvd_sub (both.2.trans (dvd_pow_self _ (by decide : 3≠0)))
        (dvd_sub (both.1.trans (powdiv fd)) (both.1.trans (powdiv ed)))
    let pr := Nat.prime_iff_prime_int.mp pp
    exact pr.not_isUnit (ca.isUnit_of_dvd' both.1 (pr.dvd_of_dvd_pow dv))
  refine ⟨fd,id,ed,hd,?_,?_⟩
  · unfold xDiff
    apply coprime_sub
    · apply powdiv
      change W ∣ e g*d g*h g
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ed _) _
    · change IsCoprime W ((b g*c g*Z g)^3)
      exact ((cb.mul_right cc).mul_right cz).pow_right
  · unfold farFactors
    exact (((zgaps id).mul_right (zgaps fd)).mul_right (zgaps hd)).mul_right (zgaps ed)

private theorem abs_close {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < fraction g (xDiff g) ∧ fraction g (xDiff g) < 1 := by
  have wp (s t : ℤ) (h : s<t) : 0<t^3-s^3 := sub_pos.mpr (cube h)
  let P := leftGap g
  let R := downGap g
  let u := Z g^3-i g^3
  let v := Z g^3-f g^3
  have pp : 0<P := wp _ _ (hg.2.2.1 0 (by decide : (0:Fin 3)<1))
  have rp : 0<R := wp _ _ (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1))
  have up : 0<u := wp _ _ (hg.2.2.1 2 (by decide : (1:Fin 3)<2))
  have vp : 0<v := wp _ _ (hg.2.2.2.1 2 (by decide : (1:Fin 3)<2))
  let C := P*(u+P)*v
  let D := R*(v+R)*u
  have cp : 0<C := by dsimp [C]; positivity
  have dp : 0<D := by dsimp [D]; positivity
  obtain ⟨low,upper,_,ver,hor⟩ := physical_cubes hg
  have rel : SixGaps.gapProduct g=C*D := by
    rw [gap_factors hg]
    unfold C D P R u v leftGap downGap farFactors
    rw [show Z g^3-h g^3=(Z g^3-i g^3)+(b g^3-a g^3) by linear_combination hor,
      show Z g^3-e g^3=(Z g^3-f g^3)+(c g^3-a g^3) by linear_combination ver]
    -- Pair each near gap with the far gap on its own axis.
    ring
  have xm : C+D<xDiff g := by
    have eq := (physical_factor hg).1
    change xDiff g=d g^3*u*v+b g^3*P*v+c g^3*R*u at eq
    have dp' : d g^3=P+R+a g^3 := by dsimp [P,R,leftGap,downGap]; linear_combination low
    have bp' : b g^3=P+a g^3 := by unfold P leftGap; ring
    have cp' : c g^3=R+a g^3 := by unfold R downGap; ring
    rw [dp',bp',cp'] at eq
    have ap : 0<a g^3 := pow_pos (hg.2.1 0 0) 3
    have den : 0<a g^3*(u*v+P*v+R*u) := by positivity
    dsimp only [C,D]
    nlinarith only [eq,den]
  have px : 0<xDiff g := (add_pos cp dp).trans xm
  have sq := pow_lt_pow_left₀ xm (add_pos cp dp).le (by decide : 2≠0)
  have both : 0<4*SixGaps.gapProduct g ∧ 4*SixGaps.gapProduct g<(xDiff g)^2 := by
    rw [rel]
    exact ⟨by positivity,by nlinarith only [sq,sq_nonneg (C-D)]⟩
  have m : (0:ℚ)<(xDiff g:ℚ)^2 := by exact_mod_cast pow_pos px 2
  unfold fraction
  exact ⟨div_pos (by exact_mod_cast both.1) m,(div_lt_one m).mpr (by exact_mod_cast both.2)⟩

/-- On the x chart the full sixth power is in the positive reduced
numerator. On the y chart only the two scaled near gaps can cancel it. -/
theorem shared_content {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {W : ℤ} (wp : 0<W)
    (qu : W ∣ pairScale (f g) (i g)) (ql : W ∣ pairScale (e g) (h g)) :
    ∃ P R : ℤ, 0<P ∧ 0<R ∧ leftGap g=W^3*P ∧ downGap g=W^3*R ∧
      W^6 ∣ (fraction g (xDiff g)).num ∧
      W^6 < ((fraction g (xDiff g)).den:ℤ) ∧
      W^6 ∣ 4*P*R*((fraction g (yDiff g)).den:ℤ) := by
  obtain ⟨fd,id,ed,hd,xc,fc⟩ := shared_units hg prim wp qu ql
  obtain ⟨_,_,_,ver,hor⟩ := physical_cubes hg
  obtain ⟨P,ep⟩ : W^3 ∣ leftGap g := by
    rw [leftGap,←hor]; exact dvd_sub (pow_dvd_pow_of_dvd id 3) (pow_dvd_pow_of_dvd hd 3)
  obtain ⟨R,er⟩ : W^3 ∣ downGap g := by
    rw [downGap,←ver]; exact dvd_sub (pow_dvd_pow_of_dvd fd 3) (pow_dvd_pow_of_dvd ed 3)
  have pp : 0<P := pos_of_mul_pos_right (ep ▸ sub_pos.mpr
    (cube (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))) (pow_nonneg wp.le 3)
  have rp : 0<R := pos_of_mul_pos_right (er ▸ sub_pos.mpr
    (cube (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))) (pow_nonneg wp.le 3)
  have eq : SixGaps.gapProduct g=W^6*(P*R*farFactors g) := by
    rw [gap_factors hg,ep,er]; ring
  obtain ⟨ap,_,ay,_,yb,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg
  have xm : xDiff g≠0 := (sub_pos.mpr (cube ((WholeSquareCyclicGrowth.comparisons hg).2.2.2.1.trans bz))).ne'
  have ym : yDiff g≠0 := (sub_pos.mpr (cube (yb.trans bz))).ne'
  let X := fraction g (xDiff g)
  let Y := fraction g (yDiff g)
  have hx : 4*SixGaps.gapProduct g*(X.den:ℤ)=X.num*(xDiff g)^2 :=
    cast_eq_cross (by unfold X fraction; push_cast; rfl) (pow_ne_zero _ xm)
  have hdv : W^6 ∣ X.num*(xDiff g)^2 := ⟨4*P*R*farFactors g*X.den,by rw [←hx,eq]; ring⟩
  have xn : W^6 ∣ X.num := (xc.pow (m:=6) (n:=2)).dvd_of_dvd_mul_right hdv
  have xl := den_gt_num (abs_close hg).1 (abs_close hg).2
  have w6 : W^6 ∣ yDiff g := by
    have zdiv : W^2 ∣ z g := by
      rw [pow_two]
      exact (mul_dvd_mul ed hd).trans
        (show e g*h g ∣ z g from ⟨d g,by change e g*d g*h g=_; ring⟩)
    have ydiv : W^2 ∣ y g := by
      rw [pow_two]
      exact (mul_dvd_mul fd id).trans
        (show f g*i g ∣ y g from ⟨a g,by change a g*f g*i g=_; ring⟩)
    rw [yDiff,show (6:ℕ)=2*3 by decide,pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd zdiv 3) (pow_dvd_pow_of_dvd ydiv 3)
  obtain ⟨m,em⟩ := w6
  have hy : 4*SixGaps.gapProduct g*(Y.den:ℤ)=Y.num*(yDiff g)^2 :=
    cast_eq_cross (by unfold Y fraction; push_cast; rfl) (pow_ne_zero _ ym)
  rw [eq,em] at hy
  have ey : 4*P*R*(Y.den:ℤ)*farFactors g=W^6*(Y.num*m^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 6 wp.ne')
    linear_combination hy
  exact ⟨P,R,pp,rp,ep,er,xn,(Int.le_of_dvd xl.1 xn).trans_lt xl.2,
    (fc.pow_left (m:=6)).dvd_of_dvd_mul_right ⟨_,ey⟩⟩


private abbrev upperScale (g : Grid ℤ) := pairScale (f g) (i g)
private abbrev outerScale (g : Grid ℤ) := pairScale (e g) (h g)
private abbrev upperFirst (g : Grid ℤ) := f g / upperScale g
private abbrev upperSecond (g : Grid ℤ) := i g / upperScale g

theorem parallel_coordinates {g : Grid ℤ} (hg : SortedRootGrid g) (hz : armDet g=0) :
    let P := upperScale g
    let Q := outerScale g
    let F := upperFirst g
    let I := upperSecond g
    0<Q ∧ Q<P ∧ 0<F ∧ 0<I ∧
      f g=P*F ∧ i g=P*I ∧ e g=Q*F ∧ h g=Q*I := by
  let P := upperScale g
  let Q := outerScale g
  let F := upperFirst g
  let I := upperSecond g
  have gp (x y : ℤ) (xp : 0<x) : 0<pairScale x y := by
    change 0<(Int.gcd x y:ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left y xp.ne'
  have pp : 0<P := gp _ _ (hg.2.1 1 2)
  have qp : 0<Q := gp _ _ (hg.2.1 0 2)
  have ff : f g=P*F := (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
  have ii : i g=P*I := (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have ee : e g=Q*(e g/Q) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
  have hh : h g=Q*(h g/Q) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have fp : 0<F := pos_of_mul_pos_right (ff ▸ hg.2.1 1 2) pp.le
  have ip : 0<I := pos_of_mul_pos_right (ii ▸ hg.2.1 2 1) pp.le
  have pp' : 0 < Int.gcd (f g) (i g) :=
    Int.gcd_pos_of_ne_zero_left _ (hg.2.1 1 2).ne'
  have cp : IsCoprime F I := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd pp')
  have cr : I*e g=F*h g := by
    change F*(h g/Q)-(e g/Q)*I=0 at hz
    rw [ee,hh]
    linear_combination -Q*hz
  have vd : F ∣ e g := cp.dvd_of_dvd_mul_left ⟨h g,cr⟩
  obtain ⟨w,ew⟩ := vd
  have wp : 0<w := pos_of_mul_pos_right (ew ▸ hg.2.1 0 2) fp.le
  have hw : h g=w*I := by
    apply mul_left_cancel₀ fp.ne'
    rw [ew] at cr
    linear_combination -cr
  have wq : Q=w := by
    change (Int.gcd (e g) (h g):ℤ)=w
    rw [ew,mul_comm F w,hw,Int.gcd_mul_left,Int.isCoprime_iff_gcd_eq_one.mp cp,mul_one]
    exact Int.eq_natAbs_of_nonneg wp.le |>.symm
  have eqe : e g=Q*F := by rw [wq,ew,mul_comm]
  have eqh : h g=Q*I := by rw [wq,hw]
  have ef : e g < f g := hg.2.2.2.1 2 (by decide : (0:Fin 3)<1)
  have qp' : Q<P := by
    rw [eqe,ff] at ef
    by_contra n
    exact not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt n) fp.le) ef
  exact ⟨qp,qp',fp,ip,ff,ii,eqe,eqh⟩

private theorem parallel_factor_aux (a d z P Q F I : ℤ)
    (out : z^3+a^3=(F^3+I^3)*Q^3)
    (up : z^3+d^3=(F^3+I^3)*P^3) :
    ((Q*F)*d*(Q*I))^3-(a*(P*F)*(P*I))^3 =
      (F*I)^3*(P^3-Q^3)*((z*Q)^3-(a*P)^3) := by
  linear_combination (F*I)^3*(Q^6*up-P^3*Q^3*out)

/-- The entire square of the difference of the two scale cubes cancels
from the y fraction. The remaining difference is a physical cube chord. -/
theorem parallel_factor {g : Grid ℤ} (hg : SortedRootGrid g) (hz : armDet g=0) :
    let P := upperScale g
    let Q := outerScale g
    let F := upperFirst g
    let I := upperSecond g
    let R := P^3-Q^3
    let M := (Z g*Q)^3-(a g*P)^3
    yDiff g=(F*I)^3*R*M ∧
      SixGaps.gapProduct g=(F*I)^3*R^2*farFactors g ∧
      fraction g (yDiff g)=4*(farFactors g:ℚ)/(((F*I)^3*M^2:ℤ):ℚ) := by
  let P := upperScale g
  let Q := outerScale g
  let F := upperFirst g
  let I := upperSecond g
  let R := P^3-Q^3
  let M := (Z g*Q)^3-(a g*P)^3
  obtain ⟨qp,lt,fp,ip,ff,ii,ee,hh⟩ := parallel_coordinates hg hz
  change 0<Q at qp
  change Q<P at lt
  change 0<F at fp
  change 0<I at ip
  change f g=P*F at ff
  change i g=P*I at ii
  change e g=Q*F at ee
  change h g=Q*I at hh
  obtain ⟨_,u,o,v,s⟩ := physical_cubes hg
  rw [ff,ii] at u
  rw [ee,hh] at o
  have eq : yDiff g=(F*I)^3*R*M := by
    change (e g*d g*h g)^3-(a g*f g*i g)^3=_
    rw [ff,ii,ee,hh]
    apply parallel_factor_aux
    · linear_combination o
    · linear_combination u
  have h : SixGaps.gapProduct g=(F*I)^3*R^2*farFactors g := by
    rw [gap_factors hg,
      show leftGap g=I^3*R by rw [leftGap,←s,ii,hh]; unfold R; ring,
      show downGap g=F^3*R by rw [downGap,←v,ff,ee]; unfold R; ring]
    ring
  refine ⟨eq,h,?_⟩
  obtain ⟨_,_,_,_,yb,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg
  have yn : yDiff g≠0 := (sub_pos.mpr (cube (yb.trans bz))).ne'
  have rn : R≠0 := (sub_pos.mpr (cube lt)).ne'
  have mn : M≠0 := by intro n; apply yn; rw [eq,n,mul_zero]
  have fn : (F:ℚ)≠0 := by exact_mod_cast fp.ne'
  have ineq : (I:ℚ)≠0 := by exact_mod_cast ip.ne'
  have rn' : (R:ℚ)≠0 := by exact_mod_cast rn
  have mn' : (M:ℚ)≠0 := by exact_mod_cast mn
  change 4*(SixGaps.gapProduct g:ℚ)/(yDiff g:ℚ)^2 =
    4*(farFactors g:ℚ)/(((F*I)^3*M^2:ℤ):ℚ)
  rw [eq,h]
  simp only [Int.cast_mul,Int.cast_pow]
  field_simp [fn,ineq,rn',mn']

/-- After the exact parallel cancellation the common arm content contributes
a sixth power to the reduced y denominator, up to the factor four. -/
theorem parallel_shared_content {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (hz : armDet g=0)
    {W : ℤ} (wp : 0<W) (qu : W ∣ upperScale g) (ql : W ∣ outerScale g) :
    W^6 ∣ 4*((fraction g (yDiff g)).den:ℤ) := by
  let P := upperScale g
  let Q := outerScale g
  let F := upperFirst g
  let I := upperSecond g
  let M := (Z g*Q)^3-(a g*P)^3
  have c := (shared_units hg prim wp qu ql).2.2.2.2.2
  obtain ⟨eq,_,fr⟩ := parallel_factor hg hz
  change yDiff g=(F*I)^3*(P^3-Q^3)*M at eq
  change fraction g (yDiff g)=4*(farFactors g:ℚ)/(((F*I)^3*M^2:ℤ):ℚ) at fr
  have m : W^3 ∣ M := dvd_sub
    (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right ql _) 3)
    (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right qu _) 3)
  have dv : W^6 ∣ (F*I)^3*M^2 := by
    rw [show (6:ℕ)=3*2 by decide,pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd m 2) _
  obtain ⟨_,_,_,_,yb,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg
  have yn : yDiff g≠0 := (sub_pos.mpr (cube (yb.trans bz))).ne'
  have dn : (F*I)^3*M^2≠0 := by
    have t := mul_ne_zero_iff.mp (eq ▸ yn)
    exact mul_ne_zero (mul_ne_zero_iff.mp t.1).1 (pow_ne_zero _ t.2)
  let Y := fraction g (yDiff g)
  have cross := cast_eq_cross (show Y=((4*farFactors g:ℤ):ℚ)/(((F*I)^3*M^2:ℤ):ℚ) by
    simpa only [Int.cast_mul,Int.cast_ofNat] using fr) dn
  have w := dv.trans (dvd_mul_left ((F*I)^3*M^2) Y.num)
  rw [←cross] at w
  exact (c.pow_left (m:=6)).dvd_of_dvd_mul_right
    (show W^6 ∣ 4*(Y.den:ℤ)*farFactors g from by
      rwa [show 4*(Y.den:ℤ)*farFactors g=4*farFactors g*Y.den by ring])


private theorem abs_chord {s t : ℤ} (sp : 0<s) (tp : 0<t) (ne : s≠t) :
    abs (s-t)*(max s t)^2 < abs (s^3-t^3) := by
  rcases lt_or_gt_of_ne ne with l|l
  · rw [max_eq_right l.le,abs_of_neg (sub_neg.mpr l),abs_of_neg (sub_neg.mpr (cube l))]
    have h := (WholeSquareFarArmSteps.gap_bounds sp l).1
    linear_combination h
  · rw [max_eq_left l.le,abs_of_pos (sub_pos.mpr l),abs_of_pos (sub_pos.mpr (cube l))]
    exact (WholeSquareFarArmSteps.gap_bounds tp l).1

/-- Two nonzero integer steps share the fast exponent, with the primitive
direction height canceled before any height upper bound is taken. -/
theorem parallel_step_budget {g : Grid ℤ} (hg : SortedRootGrid g) (zero : armDet g=0) :
    let j := upperScale g-outerScale g
    let m := abs (upperSecond g*c g-upperFirst g*b g)
    0 < j ∧ 0 < m ∧ j*m*(adjacentMin g:ℤ)^7 <
      (score g 1:ℤ)^7*smallerArm g^2 := by
  let P := upperScale g
  let Q := outerScale g
  let F := upperFirst g
  let I := upperSecond g
  let H := max F I
  let U := smallerArm g
  let L := lowerMiddle g
  let S : ℤ := adjacentMin g
  let k : ℤ := score g 1
  let j := P-Q
  let m := |I*c g-F*b g|
  obtain ⟨qp,pq,fp,ip,ff,ii,ee,hh⟩ := parallel_coordinates hg zero
  change 0<Q at qp
  change Q<P at pq
  change 0<F at fp
  change 0<I at ip
  change f g=P*F at ff
  change i g=P*I at ii
  change e g=Q*F at ee
  change h g=Q*I at hh
  have jp : 0<j := sub_pos.mpr pq
  have hp : 0<H := fp.trans_le (le_max_left _ _)
  have ap : 0<a g := hg.2.1 0 0
  have bp : 0<b g := hg.2.1 0 1
  have cp : 0<c g := hg.2.1 1 0
  have up : 0<U := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have lp : 0<L := lt_min bp cp
  have sp : 0<S := by
    change 0<(adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have kp : 0<k := by change 0<(score g 1:ℤ); exact_mod_cast score_pos hg 1
  obtain ⟨_,_,_,ver,hor⟩ := physical_cubes hg
  have en : I≠F := by
    intro eq
    have e : f g=i g := by rw [ff,ii,eq]
    exact (by decide : (1:Fin 3)≠2) (hg.1 e).1
  have link : (I*c g)^3-(F*b g)^3=(I^3-F^3)*a g^3 := by
    rw [ff,ee] at ver
    rw [ii,hh] at hor
    linear_combination -I^3*ver+F^3*hor
  have cn : I*c g≠F*b g := by
    intro eq
    rw [eq,sub_self] at link
    exact (mul_ne_zero (sub_ne_zero.mpr (fun e => en (cube.injective e))) (pow_ne_zero _ ap.ne')) link.symm
  have mp : 0 < m := abs_pos.mpr (sub_ne_zero.mpr cn)
  have chord := abs_chord (mul_pos ip cp) (mul_pos fp bp) cn
  rw [link,abs_mul,abs_of_pos (pow_pos ap 3)] at chord
  have hh' : H*L ≤ max (I*c g) (F*b g) := by
    rcases max_choice F I with v|v
    · rw [show H=F from v]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) fp.le).trans (le_max_right _ _)
    · rw [show H=I from v]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) ip.le).trans (le_max_left _ _)
  have hi : |I^3-F^3|<H^3 := by
    apply abs_lt.mpr
    exact ⟨by linarith only [cube.monotone (show F≤H from le_max_left _ _),pow_pos ip 3],
      by linarith only [cube.monotone (show I≤H from le_max_right _ _),pow_pos fp 3]⟩
  have mL : m*L^2 < H*a g^3 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hp 2)).mp
    have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hp lp).le hh' 2) mp.le
    have l := (le.trans_lt chord).trans (mul_lt_mul_of_pos_right hi (pow_pos ap 3))
    linear_combination (norm := (ring_nf; omega)) l
  obtain ⟨lo,hi⟩ := separation_at_both_rectangles hg
  change a g*S≤k*L at lo
  change d g*S≤k*U at hi
  have mS : m*S^3 < H*k^3*L := by
    apply (mul_lt_mul_iff_left₀ (pow_pos lp 2)).mp
    have l := mul_lt_mul_of_pos_right mL (pow_pos sp 3)
    have r := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos ap sp).le lo 3) hp.le
    linear_combination (norm := (ring_nf; omega)) l+r
  have ls : L*S≤k*U :=
    (mul_le_mul_of_nonneg_right (arm_interval hg).2.1.le sp.le).trans hi
  have m4 : m*S^4<H*k^4*U := by
    have l := mul_lt_mul_of_pos_right mS sp
    have r := mul_le_mul_of_nonneg_left ls (mul_nonneg hp.le (pow_nonneg kp.le 3))
    linear_combination (norm := (ring_nf; omega)) l+r
  have vx : (f g-e g)*(f g)^2<d g^3 := by
    have l := (WholeSquareFarArmSteps.gap_bounds (hg.2.1 0 2)
      (hg.2.2.2.1 2 (by decide : (0:Fin 3)<1))).1
    have r := cube (hg.2.2.1 1 (by decide : (0:Fin 3)<1))
    linarith only [l,r,ver,pow_pos ap 3]
  have vy : (i g-h g)*(i g)^2<d g^3 := by
    have l := (WholeSquareFarArmSteps.gap_bounds (hg.2.1 2 0)
      (hg.2.2.1 2 (by decide : (0:Fin 3)<1))).1
    have r := cube (hg.2.2.2.1 1 (by decide : (0:Fin 3)<1))
    linarith only [l,r,hor,pow_pos ap 3]
  have jH : j*H*U^2<d g^3 := by
    rcases max_choice F I with v|v
    · rw [show H=F from v,show j*F=f g-e g by rw [ff,ee]; unfold j; ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le (min_le_left _ _) 2)
        (sub_nonneg.mpr (hg.2.2.2.1 2 (by decide : (0:Fin 3)<1)).le)).trans_lt vx
    · rw [show H=I from v,show j*I=i g-h g by rw [ii,hh]; unfold j; ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le (min_le_right _ _) 2)
        (sub_nonneg.mpr (hg.2.2.1 2 (by decide : (0:Fin 3)<1)).le)).trans_lt vy
  have j3 : j*H*S^3<k^3*U := by
    apply (mul_lt_mul_iff_left₀ (pow_pos up 2)).mp
    have r := pow_le_pow_left₀ (mul_pos (hg.2.1 1 1) sp).le hi 3
    have l := mul_lt_mul_of_pos_right jH (pow_pos sp 3)
    linear_combination (norm := (ring_nf; omega)) l+r
  refine ⟨jp,mp,?_⟩
  change j*m*S^7<k^7*U^2
  apply (mul_lt_mul_iff_left₀ hp).mp
  calc
    j*m*S^7*H = (j*H*S^3)*(m*S^4) := by ring
    _ < (k^3*U)*(H*k^4*U) := mul_lt_mul'' j3 m4 (by positivity) (by positivity)
    _ = _ := by ring

theorem fast_parallel_steps {g : Grid ℤ} (hg : SortedRootGrid g) (zero : armDet g=0)
    {B : ℤ} (bp : 0<B) (fast : Z g^2≤B*(adjacentMin g:ℤ)^7) :
    let j := upperScale g-outerScale g
    let m := abs (upperSecond g*c g-upperFirst g*b g)
    0 < j ∧ 0 < m ∧ j*m < B*(score g 1:ℤ)^7 := by
  let j := upperScale g-outerScale g
  let m := |upperSecond g*c g-upperFirst g*b g|
  let k : ℤ := score g 1
  obtain ⟨jp,mp,h⟩ := parallel_step_budget hg zero
  change 0<j at jp
  change 0 < m at mp
  change j*m*(adjacentMin g:ℤ)^7<k^7*smallerArm g^2 at h
  have kp : 0<k := by change 0<(score g 1:ℤ); exact_mod_cast score_pos hg 1
  have up : 0<smallerArm g := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have hi := pow_lt_pow_left₀ (arm_interval hg).2.2.2.1 up.le (by decide : 2≠0)
  refine ⟨jp,mp,?_⟩
  change j*m<B*k^7
  apply (mul_lt_mul_iff_left₀ (pow_pos (hg.2.1 2 2) 2)).mp
  have l := mul_le_mul_of_nonneg_left fast (mul_pos jp mp).le
  have r := mul_lt_mul_of_pos_left h bp
  have t := mul_lt_mul_of_pos_left hi (mul_pos bp (pow_pos kp 7))
  linear_combination (norm := (ring_nf; omega)) l+r+t


/-- The two denominators have a common lower height constraint even when
the arm determinant is nonzero. -/
theorem smaller_denominator_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {W : ℤ} (wp : 0<W)
    (qu : W ∣ upperScale g) (ql : W ∣ outerScale g) :
    W^12 < d g^6*(min (fraction g (xDiff g)).den (fraction g (yDiff g)).den:ℤ) := by
  let X := (fraction g (xDiff g)).den
  let Y := (fraction g (yDiff g)).den
  let p := leftGap g
  let r := downGap g
  obtain ⟨P,R,pp,rp,ep,er,_,hx,hy⟩ := shared_content hg prim wp qu ql
  have pq : 0<p := by change 0<leftGap g; rw [ep]; positivity
  have rq : 0<r := by change 0<downGap g; rw [er]; positivity
  have ap : 0<a g^3 := pow_pos (hg.2.1 0 0) 3
  have hr : d g^3=a g^3+(p+r) := by
    unfold p r leftGap downGap
    linear_combination (physical_cubes hg).1
  have u : W^3≤p := by
    change W^3≤leftGap g
    rw [ep]
    exact le_mul_of_one_le_right (pow_nonneg wp.le 3) (by omega)
  have w : W<d g := cube.lt_iff_lt.mp (by linarith only [u,hr,rq,ap])
  have d6 : 0<d g^6 := pow_pos (hg.2.1 1 1) 6
  change W^6 < (X:ℤ) at hx
  have xh : W^12<d g^6*(X:ℤ) := by
    have le := pow_le_pow_left₀ wp.le w.le 6
    calc
      W^12 = W^6*W^6 := by ring
      _ ≤ d g^6*W^6 := mul_le_mul_of_nonneg_right le (pow_nonneg wp.le 6)
      _ < _ := mul_lt_mul_of_pos_left hx d6
  have yp : 0<(Y:ℤ) := by exact_mod_cast (fraction g (yDiff g)).den_pos
  have low := Int.le_of_dvd (show 0<4*P*R*(Y:ℤ) by positivity) hy
  have low' := mul_le_mul_of_nonneg_left low (pow_nonneg wp.le 6)
  have rel : p*r=W^6*(P*R) := by
    unfold p r
    rw [ep,er]
    ring
  have p4 : 4*p*r < (d g^3)^2 := by
    have l : p+r<d g^3 := by linarith only [hr,ap]
    nlinarith only [pow_lt_pow_left₀ l (add_pos pq rq).le (by decide : 2≠0),
      sq_nonneg (p-r)]
  have yh : W^12<d g^6*(Y:ℤ) := by
    calc
      W^12 = W^6*W^6 := by ring
      _ ≤ W^6*(4*P*R*(Y:ℤ)) := low'
      _ = 4*p*r*(Y:ℤ) := by linear_combination -4*(Y:ℤ)*rel
      _ < (d g^3)^2*(Y:ℤ) := mul_lt_mul_of_pos_right p4 yp
      _ = _ := by ring
  change W^12 < d g^6*(min X Y:ℤ)
  rcases le_total (X:ℤ) (Y:ℤ) with l|l
  · rw [min_eq_left l]; exact xh
  · rw [min_eq_right l]; exact yh

theorem shared_arm_step {g : Grid ℤ} (hg : SortedRootGrid g)
    {W : ℤ} (qu : W ∣ upperScale g) (ql : W ∣ outerScale g) :
    W*(adjacentMin g:ℤ)^3<(score g 1:ℤ)^3*smallerArm g := by
  let U := smallerArm g
  have up : 0<U := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have spu : 0<(adjacentMin g:ℤ) := by
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have step (u v : ℤ) (vp : 0<v) (vu : v<u) (wu : W ∣ u) (wv : W ∣ v)
      (cl : u^3-v^3<d g^3) : W*u^2<d g^3 :=
    (mul_le_mul_of_nonneg_right (Int.le_of_dvd (sub_pos.mpr vu) (dvd_sub wu wv))
      (sq_nonneg u)).trans_lt ((WholeSquareFarArmSteps.gap_bounds vp vu).1.trans cl)
  obtain ⟨_,_,_,ver,hor⟩ := physical_cubes hg
  have vx := step (f g) (e g) (hg.2.1 0 2) (hg.2.2.2.1 2 (by decide : (0:Fin 3)<1))
    (qu.trans (Int.gcd_dvd_left _ _)) (ql.trans (Int.gcd_dvd_left _ _))
    (by linarith only [ver,cube (hg.2.2.1 1 (by decide : (0:Fin 3)<1)),pow_pos (hg.2.1 0 0) 3])
  have vy := step (i g) (h g) (hg.2.1 2 0) (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
    (qu.trans (Int.gcd_dvd_right _ _)) (ql.trans (Int.gcd_dvd_right _ _))
    (by linarith only [hor,cube (hg.2.2.2.1 1 (by decide : (0:Fin 3)<1)),pow_pos (hg.2.1 0 0) 3])
  have cut : W*U^2<d g^3 := by
    rcases min_choice (f g) (i g) with h|h
    · rw [show U=f g from h]; exact vx
    · rw [show U=i g from h]; exact vy
  have ds : 0 < d g*(adjacentMin g:ℤ) := mul_pos (hg.2.1 1 1) spu
  have sep : d g*(adjacentMin g:ℤ) ≤ (score g 1:ℤ)*U :=
    (separation_at_both_rectangles hg).2
  have hi := pow_le_pow_left₀ ds.le sep 3
  change W*(adjacentMin g:ℤ)^3 < (score g 1:ℤ)^3*U
  apply (mul_lt_mul_iff_left₀ (pow_pos up 2)).mp
  have h := mul_lt_mul_of_pos_right cut (pow_pos spu 3)
  linear_combination (norm := (ring_nf; omega)) h+hi

theorem fast_shared_arm_cut {g : Grid ℤ} (hg : SortedRootGrid g)
    {W B : ℤ} (wp : 0<W) (bp : 0<B)
    (qu : W ∣ upperScale g) (ql : W ∣ outerScale g) (fast : Z g^2 ≤ B*(adjacentMin g:ℤ)^7) :
    W^7 < B^3*(score g 1:ℤ)^21*Z g := by
  let k : ℤ := score g 1
  let S : ℤ := adjacentMin g
  have kp : 0<k := by change 0<(score g 1:ℤ); exact_mod_cast score_pos hg 1
  have sp : 0<S := by
    change 0<(adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have main := (shared_arm_step hg qu ql).trans
    (mul_lt_mul_of_pos_left (arm_interval hg).2.2.2.1 (pow_pos kp 3))
  change W*S^3<k^3*Z g at main
  change Z g^2 ≤ B*S^7 at fast
  change W^7 < B^3*k^21*Z g
  have f := pow_le_pow_left₀ (sq_nonneg (Z g)) fast 3
  have h := pow_lt_pow_left₀ main (mul_pos wp (pow_pos sp 3)).le (by decide : 7≠0)
  have z6 : 0 < Z g^6 := pow_pos (hg.2.1 2 2) 6
  apply (mul_lt_mul_iff_left₀ z6).mp
  calc
    W^7*Z g^6 = W^7*(Z g^2)^3 := by ring
    _ ≤ W^7*(B*S^7)^3 := mul_le_mul_of_nonneg_left f (pow_nonneg wp.le 7)
    _ = B^3*(W*S^3)^7 := by ring
    _ < B^3*(k^3*Z g)^7 := mul_lt_mul_of_pos_left h (pow_pos bp 3)
    _ = _ := by ring

theorem unit_fast_nonparallel {g : Grid ℤ} (hg : SortedRootGrid g)
    (hk : score g 1=1) (fast : Z g^2≤(adjacentMin g:ℤ)^7) : armDet g≠0 := by
  intro zero
  obtain ⟨jp,mp,h⟩ := fast_parallel_steps hg zero (B:=1) (by decide) (by simpa using fast)
  let j := upperScale g-outerScale g
  let m := abs (upperSecond g*c g-upperFirst g*b g)
  change 0 < j at jp
  change 0 < m at mp
  change j*m < 1*(score g 1:ℤ)^7 at h
  rw [hk] at h
  have low : 1 ≤ j*m := by
    have jm := mul_le_mul (show 1 ≤ j by omega) (show 1 ≤ m by omega)
      (by decide : (0:ℤ)≤1) jp.le
    simpa using jm
  exact not_lt_of_ge low (by simpa using h)

#print axioms gap_factors
#print axioms physical_factor
#print axioms shared_content
#print axioms parallel_coordinates
#print axioms parallel_factor
#print axioms parallel_shared_content
#print axioms parallel_step_budget
#print axioms fast_parallel_steps
#print axioms smaller_denominator_floor
#print axioms shared_arm_step
#print axioms fast_shared_arm_cut
#print axioms unit_fast_nonparallel

end OMA.SemiMagicCubes.WholeSquareSpectralArmContent
