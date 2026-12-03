import WholeSquareJointInterpolation

/-! Convexity of the ordinary-root interpolation weight as a function
of the middle root for fixed left and right cube gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open RootDeterminantUpper WholeSquareJointInterpolation WholeSquareDetRatio Set

def ratePoly (x : ℝ) : ℝ := x+x^2
def curvaturePoly (x : ℝ) : ℝ := x^4+2*x^5-x^2

private theorem polynomial_sign {p q s : ℝ}
    (p1 : 1<p) (q0 : 0<q) (q1 : q<1) (s1 : s<1)
    (half : 1/2<s → 1/2<q) :
    0 < (1-2*s)*(ratePoly p-ratePoly q)^2+curvaturePoly p-curvaturePoly q := by
  have p24 : p^2 ≤ p^4 := pow_le_pow_right₀ p1.le (by decide)
  have q2 : q^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ q0.le q1.le 2
  have q24 : q^4 ≤ q^2 := by
    simpa only [one_mul,← pow_add] using mul_le_mul_of_nonneg_right q2 (sq_nonneg q)
  have pq5 : q^5 < p^5 :=
    pow_lt_pow_left₀ (q1.trans p1) q0.le (by decide)
  have f : curvaturePoly q < curvaturePoly p := by
    unfold curvaturePoly
    linarith only [p24,q24,pq5]
  rcases le_or_gt s (1/2) with small | large
  · have e := mul_nonneg (show 0≤1-2*s by linarith only [small])
      (sq_nonneg (ratePoly p-ratePoly q))
    linarith only [e,f]
  have qh := half large
  have qsq : (1/2:ℝ)^2 ≤ q^2 :=
    pow_le_pow_left₀ (by norm_num) qh.le 2
  have fac : 0<q^4+2*q^3+3*q^2+q-1 := by
    linarith only [qsq,qh,pow_nonneg q0.le 4,pow_nonneg q0.le 3]
  have pcube : 1≤p^3 := one_le_pow₀ p1.le
  have psq : 1≤p^2 := one_le_pow₀ p1.le
  have pa : 0≤(p^3-1)*(p^2-1) := mul_nonneg (sub_nonneg.mpr pcube) (sub_nonneg.mpr psq)
  have pb : 0≤(ratePoly p-2)*ratePoly q := by
    apply mul_nonneg
    · unfold ratePoly; linarith only [p1,psq]
    · unfold ratePoly; positivity
  have g : 0<curvaturePoly p-curvaturePoly q-(ratePoly p-ratePoly q)^2 := by
    calc
      _ < 2*((1-q)*(q^4+2*q^3+3*q^2+q-1)+(p^3-1)*(p^2-1)+(ratePoly p-2)*ratePoly q) :=
        by linarith only [mul_pos (sub_pos.mpr q1) fac,pa,pb]
      _ = _ := by unfold ratePoly curvaturePoly; ring
  have more := mul_nonneg (show 0≤2*(1-s) by linarith only [s1])
    (sq_nonneg (ratePoly p-ratePoly q))
  nlinarith only [g,more]

noncomputable def centerWeight (A B x : ℝ) : ℝ :=
  (x-rootAt (-A) x)/(rootAt B x-rootAt (-A) x)

noncomputable def rate (H x : ℝ) : ℝ := (x+rootAt H x)/(rootAt H x)^2

noncomputable def centerFirst (A B x : ℝ) : ℝ :=
  centerWeight A B x*(1-centerWeight A B x)*(rate B x-rate (-A) x)

noncomputable def centerSecond (A B x : ℝ) : ℝ :=
  centerWeight A B x*(1-centerWeight A B x)/x^2 *
    ((1-2*centerWeight A B x)*(ratePoly (x/rootAt (-A) x)-ratePoly (x/rootAt B x))^2+
      curvaturePoly (x/rootAt (-A) x)-curvaturePoly (x/rootAt B x))

private theorem roots_order {A B x : ℝ} (ap : 0<A) (bp : 0<B) (dom : 0<x^3-A) :
    0<rootAt (-A) x ∧ rootAt (-A) x<x ∧ x<rootAt B x := by
  have left : 0<x^3+(-A) := by linarith only [dom]
  have right : 0<x^3+B := by linarith only [dom,ap,bp]
  have cube : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  refine ⟨root_pos left,cube.lt_iff_lt.mp ?_,cube.lt_iff_lt.mp ?_⟩
  · rw [show (rootAt (-A) x)^3=x^3+(-A) from root_cube left]
    linarith only [ap]
  · rw [show (rootAt B x)^3=x^3+B from root_cube right]
    linarith only [bp]

private theorem rate_deriv {H x : ℝ} (xp : 0<x) (dom : 0<x^3+H) :
    HasDerivAt (rate H) (-curvaturePoly (x/rootAt H x)/x^2) x := by
  let y := rootAt H x
  have yp : 0<y := root_pos dom
  have der := first_deriv dom
  have h := ((hasDerivAt_id x).add der).div (der.pow 2) (pow_ne_zero 2 yp.ne')
  apply h.congr_deriv
  unfold rootFirst curvaturePoly
  change ((1+x^2/y^2)*y^2-(x+y)*((2:ℕ)*y^(2-1)*(x^2/y^2)))/(y^2)^2 =
    -((x/y)^4+2*(x/y)^5-(x/y)^2)/x^2
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [xp.ne',yp.ne']
  ring

private theorem rate_relation {H x : ℝ} (yp : 0<rootAt H x) :
    x*rate H x = ratePoly (x/rootAt H x) := by
  unfold rate ratePoly
  field_simp [yp.ne']
  ring

theorem center_deriv {A B x : ℝ} (ap : 0<A) (bp : 0<B) (dom : 0<x^3-A) :
    HasDerivAt (centerWeight A B) (centerFirst A B x) x := by
  let l := rootAt (-A) x
  let r := rootAt B x
  obtain ⟨lp,lx,xr⟩ := roots_order ap bp dom
  have rp : 0<r := (lp.trans lx).trans xr
  have lr : 0<r-l := sub_pos.mpr (lx.trans xr)
  have dl := first_deriv (show 0<x^3+(-A) by linarith only [dom])
  have dr := first_deriv (show 0<x^3+B by linarith only [dom,ap,bp])
  have h := ((hasDerivAt_id x).sub dl).div (dr.sub dl) lr.ne'
  apply h.congr_deriv
  unfold centerFirst centerWeight rate rootFirst
  change ((1-x^2/l^2)*(r-l)-(x-l)*(x^2/r^2-x^2/l^2))/(r-l)^2 =
    ((x-l)/(r-l))*(1-(x-l)/(r-l))*((x+r)/r^2-(x+l)/l^2)
  have ln : l≠0 := lp.ne'
  field_simp [ln,rp.ne',lr.ne']
  ring

theorem center_first_deriv {A B x : ℝ} (ap : 0<A) (bp : 0<B) (dom : 0<x^3-A) :
    HasDerivAt (centerFirst A B) (centerSecond A B x) x := by
  let w := centerWeight A B x
  let d := rate B x-rate (-A) x
  let p := x/rootAt (-A) x
  let q := x/rootAt B x
  let k := ratePoly p-ratePoly q
  obtain ⟨lp,lx,xr⟩ := roots_order ap bp dom
  have xp : 0<x := lp.trans lx
  have rp : 0<rootAt B x := xp.trans xr
  have e : x*d = -k := by
    unfold d k p q
    linarith only [rate_relation (x := x) lp,rate_relation (x := x) rp]
  have dsq : d^2*x^2=k^2 := calc
    _ = (x*d)^2 := by ring
    _ = _ := by rw [e]; ring
  have hw := center_deriv ap bp dom
  have hl := rate_deriv xp (show 0<x^3+(-A) by linarith only [dom])
  have hr := rate_deriv xp (show 0<x^3+B by linarith only [dom,ap,bp])
  have h := (hw.mul ((hasDerivAt_const x (1:ℝ)).sub hw)).mul (hr.sub hl)
  apply h.congr_deriv
  change (w*(1-w)*d*(1-w)+w*(0-w*(1-w)*d))*d+
    w*(1-w)*(-curvaturePoly q/x^2 - -curvaturePoly p/x^2) =
      w*(1-w)/x^2*((1-2*w)*k^2+curvaturePoly p-curvaturePoly q)
  field_simp [xp.ne']
  linear_combination w*(1-w)*(1-2*w)*dsq

theorem center_second_pos {A B x : ℝ} (ap : 0<A) (bp : 0<B) (dom : 0<x^3-A) :
    0<centerSecond A B x := by
  let l := rootAt (-A) x
  let r := rootAt B x
  let w := centerWeight A B x
  let p := x/l
  let q := x/r
  obtain ⟨lp,lx,xr⟩ := roots_order ap bp dom
  have xp : 0<x := lp.trans lx
  have rp : 0<r := xp.trans xr
  have lr : 0<r-l := sub_pos.mpr (lx.trans xr)
  have wp : 0<w := div_pos (sub_pos.mpr lx) lr
  have w1 : w<1 := (div_lt_iff₀ lr).mpr (by linarith only [xr])
  have p1 : 1<p := (lt_div_iff₀ lp).mpr (by simpa only [one_mul] using lx)
  have q0 : 0<q := div_pos xp rp
  have q1 : q<1 := (div_lt_iff₀ rp).mpr (by simpa only [one_mul] using xr)
  have half (hw : 1/2<w) : 1/2<q := by
    apply (lt_div_iff₀ rp).mpr
    have hu := (lt_div_iff₀ lr).mp (show 1/2<(x-l)/(r-l) from hw)
    linarith only [hu,lp]
  change 0<w*(1-w)/x^2*((1-2*w)*(ratePoly p-ratePoly q)^2+curvaturePoly p-curvaturePoly q)
  exact mul_pos (div_pos (mul_pos wp (sub_pos.mpr w1)) (pow_pos xp 2))
    (polynomial_sign p1 q0 q1 w1 half)

#print axioms center_deriv
#print axioms center_first_deriv
#print axioms center_second_pos

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
