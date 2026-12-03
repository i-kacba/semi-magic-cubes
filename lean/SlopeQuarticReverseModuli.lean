import SlopeQuarticReversePair

/-! Marked moduli of the reverse covers. The compactification, branch
multiplicities and applications of Riemann--Hurwitz are written arguments. -/
namespace OMA.SemiMagicCubes.SlopeQuarticReverse

def center {R : Type*} [CommRing R] (q : R) : R := q*coeff q
def radSq {R : Type*} [CommRing R] (q : R) : R := 4*q^2*(1-q)^2*(q^2-q+1)
def pencil {R : Type*} [CommRing R] (q l : R) : R := l^2-2*center q*l+q^4
def mixed {R : Type*} [CommRing R] (q r : R) : R := q^4+r^4-2*center q*center r
def jMark (q r : ℚ) : ℚ := (mixed q r)^2/(4*radSq q*radSq r)
def level {R : Type*} [CommRing R] (j q r : R) : R :=
  (mixed q r)^2-4*j*radSq q*radSq r

theorem pencil_center {R : Type*} [CommRing R] (q l : R) :
    pencil q l=(l-center q)^2-radSq q := by unfold pencil center radSq coeff; ring

theorem mixed_center {R : Type*} [CommRing R] (q r : R) :
    mixed q r=(center q-center r)^2-radSq q-radSq r := by
  unfold mixed center radSq coeff; ring

theorem pencil_factors {R : Type*} [CommRing R] (q s l : R) (hs : s^2=q^2-q+1) :
    pencil q l=(l-q*(coeff q-2*(1-q)*s))*(l-q*(coeff q+2*(1-q)*s)) := by
  unfold pencil center coeff
  linear_combination (4*q^2*(1-q)^2)*hs

theorem branch_product {R : Type*} [CommRing R] (q s : R) (hs : s^2=q^2-q+1) :
    (q*(coeff q-2*(1-q)*s))*(q*(coeff q+2*(1-q)*s))=q^4 := by
  unfold coeff
  linear_combination -(4*q^2*(1-q)^2)*hs

theorem pencil_reflect {R : Type*} [CommRing R] (q l : R) :
    pencil (1-q) (1-l)=pencil q l := by unfold pencil center coeff; ring

theorem pencil_invert {F : Type*} [Field F] {q l : F} (hq : q≠0) (hl : l≠0) :
    q^4*l^2*pencil q⁻¹ l⁻¹=pencil q l := by
  unfold pencil center coeff
  field_simp [hq,hl]
  ring

theorem inverse_disc {F : Type*} [Field F] {q l : F} (hl : l≠0) :
    l^2*D (1/l) q = -3*pencil q l := by
  unfold D pencil center coeff
  field_simp [hl]
  ring

theorem pair_resultant {R : Type*} [CommRing R] (q r s t : R)
    (hs : s^2=radSq q) (ht : t^2=radSq r) :
    pencil r (center q-s)*pencil r (center q+s) =
      (mixed q r)^2-4*radSq q*radSq r := by
  rw [pencil_center,pencil_center,mixed_center,←hs,←ht]
  ring

theorem mixed_reflect {R : Type*} [CommRing R] (q r : R) :
    mixed (1-q) (1-r)=mixed q r ∧ radSq (1-q)=radSq q := by
  constructor <;> simp only [mixed,center,coeff,radSq] <;> ring

theorem mixed_invert {F : Type*} [Field F] {q r : F} (hq : q≠0) (hr : r≠0) :
    q^4*r^4*mixed q⁻¹ r⁻¹=mixed q r ∧ q^8*radSq q⁻¹=radSq q := by
  constructor <;> simp only [mixed,center,coeff,radSq] <;> field_simp [hq,hr] <;> ring

theorem mixed_at_boundary {R : Type*} [CommRing R] (r : R) :
    mixed (r^3) r =
      -r^4*(1-r)^2*(7+2*r+r^2*(5-4*r)+5*r^4+2*r^5+7*r^6) := by
  unfold mixed center coeff
  ring

private theorem mixed_over {q r : ℝ} (q0 : q≠0) (r0 : r≠0) :
    mixed q r/(q*r)=(r-q)^4/(q*r)+4*(1-coeff r)*q^2+
      6*(coeff r-r)*q+4*r^2-4*coeff r := by
  unfold mixed center coeff
  field_simp [q0,r0]
  ring

/-- In the common positive window the quadratic moduli invariant is nonzero. -/
theorem mixed_negative {q r : ℝ} (q0 : 0<q) (qr : q<r) (r1 : r<1) (win : r^3<q) :
    mixed q r<0 := by
  have rp := q0.trans qr
  by_cases small : r≤1/2
  · have c (x : ℝ) (xp : 0<x) (xs : x≤1/2) : 1≤coeff x := by
      unfold coeff
      nlinarith only [mul_nonneg (show 0≤1-x by linarith) (show 0≤1-2*x by linarith)]
    have a := c q q0 (qr.le.trans small)
    have b := c r rp small
    have qq : q^3<q := by
      simpa using pow_lt_pow_right_of_lt_one₀ q0 (qr.trans r1) (by decide : 1<3)
    have pq := qq.trans qr
    rw [show mixed q r=q*(q^3)+r*(r^3)-2*(q*r)*(coeff q*coeff r) by
      unfold mixed center; ring]
    have p := mul_le_mul a b (by norm_num : (0:ℝ)≤1) (le_trans (by norm_num) a)
    have ll := mul_le_mul_of_nonneg_left p (show 0≤2*(q*r) by positivity)
    nlinarith only [ll,mul_lt_mul_of_pos_left pq q0,mul_lt_mul_of_pos_left win rp]
  · have c1 : 0≤1-coeff r := by
      unfold coeff
      nlinarith only [mul_nonneg (show 0≤2*r-1 by linarith) (sub_nonneg.mpr r1.le)]
    let a := r^3
    let w := (r-q)/(r-a)
    have a0 : 0<a := pow_pos rp 3
    have aq : a<q := win
    have ar : a<r := aq.trans qr
    have w0 : 0<w := div_pos (sub_pos.mpr qr) (sub_pos.mpr ar)
    have w1 : w<1 := (div_lt_one (sub_pos.mpr ar)).mpr (by linarith only [aq])
    have w4 : w^4≤w := by
      simpa using (pow_lt_pow_right_of_lt_one₀ w0 w1 (by decide : 1<4)).le
    have term : r-q=w*(r-a) := ((div_mul_cancel₀ _ (sub_pos.mpr ar).ne') : w*(r-a)=_).symm
    have aff : w*a+(1-w)*r=q := by linarith only [term]
    have v : (r-q)^4/(q*r)≤w*((r-a)^4/(a*r)) := by
      calc
        _ ≤ (r-q)^4/(a*r) := div_le_div_of_nonneg_left (by positivity) (mul_pos a0 rp)
          (mul_le_mul_of_nonneg_right aq.le rp.le)
        _ = w^4*((r-a)^4/(a*r)) := by rw [term,mul_pow,mul_div_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right w4 (by positivity)
    have sq : q^2≤w*a^2+(1-w)*r^2 := by
      calc
        _ ≤ (a+r)*q-a*r := by nlinarith only [mul_nonneg (sub_nonneg.mpr aq.le) (sub_nonneg.mpr qr.le)]
        _ = _ := by linear_combination -(a+r)*aff
    have caff := congrArg (fun x => 6*(coeff r-r)*x) aff
    have cv : mixed q r/(q*r)≤w*(mixed a r/(a*r))+(1-w)*(mixed r r/(r*r)) := by
      rw [mixed_over q0.ne' rp.ne',mixed_over a0.ne' rp.ne',mixed_over rp.ne' rp.ne']
      simp only [sub_self,zero_pow (by decide : 4≠0),zero_div,zero_add]
      have sq' := mul_le_mul_of_nonneg_left sq (show 0≤4*(1-coeff r) by positivity)
      nlinarith only [v,sq',caff]
    have ma : mixed a r<0 := by
      dsimp [a]
      rw [mixed_at_boundary]
      have h : 0<5-4*r := by linarith only [r1]
      have p : 0 < r^4*(1-r)^2*(7+2*r+r^2*(5-4*r)+5*r^4+2*r^5+7*r^6) := by
        have := sub_pos.mpr r1
        positivity
      rwa [neg_mul,neg_mul,neg_lt_zero]
    have mr : mixed r r<0 := by
      rw [mixed_center]; simp only [sub_self,zero_pow (by decide : 2≠0),zero_sub]
      have t : 0<r^2-r+1 := by nlinarith only [sq_nonneg (r-1/2)]
      have p : 0<radSq r := by unfold radSq; positivity
      linarith only [p]
    have ne := add_neg (mul_neg_of_pos_of_neg w0 (div_neg_of_neg_of_pos ma (mul_pos a0 rp)))
      (mul_neg_of_pos_of_neg (sub_pos.mpr w1) (div_neg_of_neg_of_pos mr (mul_pos rp rp)))
    simpa using (div_lt_iff₀ (mul_pos q0 rp)).mp (cv.trans_lt ne)

private theorem mixed_cast (q r : ℚ) : ((mixed q r : ℚ):ℝ)=mixed (q:ℝ) (r:ℝ) := by
  simp [mixed,center,coeff]

private theorem radSq_cast (q : ℚ) : ((radSq q : ℚ):ℝ)=radSq (q:ℝ) := by
  simp [radSq]

theorem compatible_j {q r : ℚ} (q0 : 0<q) (qr : q<r) (r1 : r<1) (win : r^3<q) :
    jMark q r≠0 ∧ jMark q r≠1 := by
  have rp := q0.trans qr
  have p (a : ℚ) (a0 : 0<a) (a1 : a<1) : 0<radSq a := by
    have n : 0<a^2-a+1 := by nlinarith only [sq_nonneg (a-1/2)]
    unfold radSq
    positivity
  have pQ := p q q0 (qr.trans r1)
  have pR := p r rp r1
  have den : 0<4*radSq q*radSq r := by positivity
  have m : mixed q r<0 := by
    have h : mixed (q:ℝ) (r:ℝ)<0 := mixed_negative (by exact_mod_cast q0)
      (by exact_mod_cast qr) (by exact_mod_cast r1) (by exact_mod_cast win)
    rw [← mixed_cast] at h
    exact_mod_cast h
  refine ⟨div_ne_zero (pow_ne_zero _ m.ne) den.ne',?_⟩
  intro j
  have jeq : (mixed q r)^2=4*radSq q*radSq r := (div_eq_iff den.ne').mp j |>.trans (one_mul _)
  let a := (q:ℝ)
  let b := (r:ℝ)
  have a0 : 0<a := by dsimp [a]; exact_mod_cast q0
  have ab : a<b := by dsimp [a,b]; exact_mod_cast qr
  have b1 : b<1 := by dsimp [b]; exact_mod_cast r1
  have bp := a0.trans ab
  have w : b^3<a := by dsimp [a,b]; exact_mod_cast win
  have pr : 0<radSq a := by dsimp [a]; rw [← radSq_cast]; exact_mod_cast pQ
  have ps : 0<radSq b := by dsimp [b]; rw [← radSq_cast]; exact_mod_cast pR
  let s := Real.sqrt (radSq a)
  let t := Real.sqrt (radSq b)
  have sq : s^2=radSq a := Real.sq_sqrt pr.le
  have tq : t^2=radSq b := Real.sq_sqrt ps.le
  have e : (mixed a b)^2=4*radSq a*radSq b := by
    simpa [a,b,mixed_cast,radSq_cast] using congrArg (fun x : ℚ => (x:ℝ)) jeq
  have H := pair_resultant a b s t sq tq
  rw [e,sub_self] at H
  have deny (l : ℝ) (L : pencil a l=0) (M : pencil b l=0) : False := by
    have ln : l≠0 := by
      rintro rfl
      apply (pow_ne_zero 4 a0.ne')
      simpa [pencil] using L
    have P := inverse_disc (q := a) ln
    have Q := inverse_disc (q := b) ln
    rw [L,mul_zero] at P
    rw [M,mul_zero] at Q
    have lo : 1/a<1/b^3 := one_div_lt_one_div_of_lt (pow_pos bp 3) w
    let c := (1/a+1/b^3)/2
    have c0 : 1<c*a := (div_lt_iff₀ a0).mp (by dsimp [c]; linarith only [lo])
    have c1 : c*b^3<1 := (lt_div_iff₀ (pow_pos bp 3)).mp (by dsimp [c]; linarith only [lo])
    exact compatible_no_collision a0 ab b1 c0 c1
      ((mul_eq_zero.mp P).resolve_left (pow_ne_zero _ ln))
      ((mul_eq_zero.mp Q).resolve_left (pow_ne_zero _ ln))
  rcases mul_eq_zero.mp H with L|R
  · exact deny _ (by rw [pencil_center,sub_sub_cancel_left,neg_sq,sq,sub_self]) L
  · exact deny _ (by rw [pencil_center,add_sub_cancel_left,sq,sub_self]) R

theorem center_norm_root {R : Type*} [CommRing R] {q : R} (hq : q^2-q+1=0) :
    center q=1-q ∧ q^4=-q ∧ radSq q=0 := by
  have h3 : q^3 = -1 := by linear_combination (q+1)*hq
  refine ⟨?_,?_,by unfold radSq; rw [hq,mul_zero]⟩
  · unfold center coeff; linear_combination 2*h3-3*hq
  · linear_combination q*h3

theorem norm_factor {R : Type*} [CommRing R] {q : R} (hq : q^2-q+1=0) (r : R) :
    mixed q r=(r-q)*(r^3+(5*q-4)*r^2+(1-5*q)*r+1) := by
  obtain ⟨m,q4,_⟩ := center_norm_root hq
  unfold mixed
  rw [m,q4]
  unfold center coeff
  linear_combination (5*r^2-5*r)*hq

theorem norm_cubic_data {R : Type*} [CommRing R] {q : R} (hq : q^2-q+1=0) :
    let a := 5*q-4
    let b := 1-5*q
    a+b = -3 ∧ a*b=21 ∧ a^2*b^2-4*b^3-4*a^3-27+18*a*b=144 ∧
      q^3+a*q^2+b*q+1=4*(1-2*q) := by
  dsimp only
  have s : 5*q-4+(1-5*q)=-3 := by ring
  have p : (5*q-4)*(1-5*q)=21 := by linear_combination -25*hq
  have h3 : q^3 = -1 := by linear_combination (q+1)*hq
  refine ⟨s,p,?_,?_⟩
  · have H : (5*q-4)^3+(1-5*q)^3=162 := by
      calc
        _ = (5*q-4+(1-5*q))^3-3*((5*q-4)*(1-5*q))*(5*q-4+(1-5*q)) := by ring
        _ = _ := by rw [s,p]; norm_num
    rw [←mul_pow,p]
    linear_combination -4*H+18*p
  · linear_combination 6*h3-9*hq

/-- Riemann--Hurwitz with the boundary ramification and diagonal budget. -/
theorem genus_from_counts (a b d u v x y g : ℕ)
    (al : a≤2) (bl : b≤2) (oriented : a≤b) (bn : 0<b)
    (dd : d=a+3*b) (e : d=u+2*x) (f : d=v+2*y) (ul : u≤2) (vl : v≤2)
    (diagonal : a=1 → b=1 → u+v≤2)
    (hurwitz : 6*b+x+y+2≤2*g+2*d) : 2≤g := by
  interval_cases a <;> interval_cases b <;> omega

theorem cross_difference {R : Type*} [CommRing R] (a b c d : R) :
    (a-c)*(b-d)-(a-d)*(b-c)=(a-b)*(c-d) := by ring

theorem cross_branch_products {R : Type*} [CommRing R] (a b s t : R) :
    ((a-s)-(b-t))*((a+s)-(b+t))=(a-b)^2-s^2-t^2+2*s*t ∧
    ((a-s)-(b+t))*((a+s)-(b-t))=(a-b)^2-s^2-t^2-2*s*t := by
  constructor <;> ring

theorem diag_level {R : Type*} [CommRing R] (j q : R) :
    level j q q=4*(1-j)*(radSq q)^2 := by
  unfold level
  rw [mixed_center]
  ring

def zeroChart {R : Type*} [CommRing R] (j q z : R) : R :=
  (1+q^8*z^4-2*coeff q*z*coeff (q^3*z))^2 -
    64*j*z^2*(1-q)^2*(1-q^3*z)^2*(q^2-q+1)*((q^3*z)^2-q^3*z+1)

theorem level_zero_chart {R : Type*} [CommRing R] (j q z : R) :
    level j q (q^3*z)=q^8*zeroChart j q z ∧
    zeroChart j 0 z=(1-8*z)^2-64*j*z^2 := by
  constructor <;> simp only [level,zeroChart,mixed,center,radSq,coeff] <;> ring

def widthGap {F : Type*} [Field F] (l q y : F) : F :=
  l*q*(1-q)*(y+l*(1-2*q)+2*q-q^2)/(2*(q-l)^2)

theorem reflected_widthGap (l q y : ℚ) (h : q-l≠0) :
    l*widthGap (1-l) (1-q) y=(1-l)*widthGap l q y := by
  unfold widthGap
  have h' : (1-q)-(1-l)≠0 := by intro e; exact h (by linarith only [e])
  field_simp [h,h']
  ring

#print axioms pencil_center
#print axioms mixed_center
#print axioms pencil_factors
#print axioms branch_product
#print axioms pencil_reflect
#print axioms pencil_invert
#print axioms inverse_disc
#print axioms pair_resultant
#print axioms mixed_reflect
#print axioms mixed_invert
#print axioms mixed_at_boundary
#print axioms mixed_negative
#print axioms compatible_j
#print axioms center_norm_root
#print axioms norm_factor
#print axioms norm_cubic_data
#print axioms genus_from_counts
#print axioms cross_difference
#print axioms cross_branch_products
#print axioms diag_level
#print axioms level_zero_chart
#print axioms reflected_widthGap

end OMA.SemiMagicCubes.SlopeQuarticReverse
