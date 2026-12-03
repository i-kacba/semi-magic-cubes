import WholeSquareInterpolationRank

/-! A quantitative bound on the positive interpolation difference. -/
namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open ResearchClaims RootDeterminantUpper WholeSquareJointInterpolation WholeSquareDetRatio Set

private theorem pow_diff {p q : ℝ} (q0 : 0≤q) (qp : q<p) (p2 : p≤2) (n : ℕ) :
    p^n-q^n ≤ ((n:ℝ)*2^(n-1))*(p-q) := by
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^n)
    (fun x => (n:ℝ)*x^(n-1)) qp (continuousOn_pow n) (fun u _ => hasDerivAt_pow n u)
  have hy0 : 0≤y := q0.trans hy.1.le
  have hy2 := hy.2.le.trans p2
  have low := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy2 (n-1))
    (Nat.cast_nonneg n : (0:ℝ)≤n)
  rw [eq] at low
  exact (div_le_iff₀ (sub_pos.mpr qp)).mp low

private theorem polynomial_upper {p q s : ℝ} (q0 : 0≤q) (qp : q<p) (p2 : p≤2)
    (s0 : 0≤ s) :
    (1-2*s)*(ratePoly p-ratePoly q)^2+curvaturePoly p-curvaturePoly q ≤ 256*(p-q) := by
  have d0 := sub_nonneg.mpr qp.le
  have d2 : p-q≤2 := by linarith only [q0,p2]
  have p0 := q0.trans qp.le
  have q2 := qp.le.trans p2
  have fac : ratePoly p-ratePoly q=(p-q)*(1+p+q) := by unfold ratePoly; ring
  have nonneg : 0≤ratePoly p-ratePoly q := by rw [fac]; positivity
  have hi : ratePoly p-ratePoly q≤5*(p-q) := by
    rw [fac]
    have := mul_le_mul_of_nonneg_left (show 1+p+q≤5 by linarith only [p2,q2]) d0
    linarith only [this]
  have sq := pow_le_pow_left₀ nonneg hi 2
  have dSq := mul_le_mul_of_nonneg_right d2 d0
  have s := mul_le_mul_of_nonneg_right (show 1-2*s≤1 by linarith only [s0])
    (sq_nonneg (ratePoly p-ratePoly q))
  have p4 := pow_diff q0 qp p2 4
  have p5 := pow_diff q0 qp p2 5
  norm_num at p4 p5
  have pSq := pow_le_pow_left₀ q0 qp.le 2
  unfold curvaturePoly
  nlinarith only [p4,p5,pSq,s,sq,dSq,d0]

theorem center_second_upper {A B x a : ℝ} (ap : 0<a)
    (dom : 0<x^3-A) (domR : 0<x^3+B)
    (lA : a≤rootAt (-A) x) (lx : rootAt (-A) x<x)
    (xr : x<rootAt B x) (xcap : x≤2*a) :
    centerSecond A B x ≤ 512*min A B/a^5 := by
  let l := rootAt (-A) x
  let r := rootAt B x
  let s := centerWeight A B x
  let p := x/l
  let q := x/r
  let d := r-l
  have lp : 0<l := ap.trans_le lA
  have xp : 0<x := lp.trans lx
  have rp : 0<r := xp.trans xr
  have dp : 0<d := sub_pos.mpr (lx.trans xr)
  have s0 : 0<s := div_pos (sub_pos.mpr lx) dp
  have s1 : s<1 := (div_lt_iff₀ dp).mpr (by linarith only [xr])
  have q0 : 0≤q := (div_pos xp rp).le
  have qp : q<p := div_lt_div_of_pos_left xp lp (lx.trans xr)
  have p2 : p≤2 := (div_le_iff₀ lp).mpr (by linarith only [xcap,lA])
  have xA : a≤x := lA.trans lx.le
  have rA : a≤r := xA.trans xr.le
  have dr : (p-q)*l*r=x*d := by dsimp [p,q,d]; field_simp [lp.ne',rp.ne']
  have pa : (p-q)*a≤2*d := by
    apply le_of_mul_le_mul_right _ ap
    have low := mul_le_mul lA rA ap.le lp.le
    have h := mul_le_mul_of_nonneg_left low (sub_nonneg.mpr qp.le)
    have k := mul_le_mul_of_nonneg_right xcap dp.le
    calc
      _ = (p-q)*(a*a) := by ring
      _ ≤ (p-q)*(l*r) := h
      _ = x*d := by linarith only [dr]
      _ ≤ 2*a*d := k
      _ = _ := by ring
  have coeff : 0≤ s*(1-s) := mul_nonneg s0.le (sub_nonneg.mpr s1.le)
  have cs := polynomial_upper q0 qp p2 s0.le
  have stepL : l^3=x^3-A := by
    have h : 0<x^3+(-A) := by linarith only [dom]
    simpa only [l,rootAt,sub_eq_add_neg] using root_cube h
  have stepR : r^3=x^3+B := root_cube domR
  have lh : (x-l)*a^2≤A := by
    have lo := mul_le_mul lA lA ap.le lp.le
    have mid : a^2 ≤ x^2+x*l+l^2 := by
      nlinarith only [lo,sq_nonneg x,mul_nonneg xp.le lp.le]
    have bound := mul_le_mul_of_nonneg_left mid (sub_nonneg.mpr lx.le)
    nlinarith only [bound,stepL]
  have rh : (r-x)*a^2≤B := by
    have lo := mul_le_mul xA xA ap.le xp.le
    have mid : a^2 ≤ r^2+r*x+x^2 := by
      nlinarith only [lo,sq_nonneg r,mul_nonneg rp.le xp.le]
    have bound := mul_le_mul_of_nonneg_left mid (sub_nonneg.mpr xr.le)
    nlinarith only [bound,stepR]
  have sD : s*d=x-l := div_mul_cancel₀ _ dp.ne'
  have rD : (1-s)*d=r-x := by dsimp only [d] at sD ⊢; linarith only [sD]
  have vL : s*(1-s)*d≤x-l := by
    rw [show s*(1-s)*d=(1-s)*(s*d) by ring,sD]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1-s≤1 by linarith only [s0])
      (sub_nonneg.mpr lx.le)
  have vR : s*(1-s)*d≤r-x := by
    rw [mul_assoc,rD]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right s1.le (sub_nonneg.mpr xr.le)
  have both : (s*(1-s)*d)*a^2≤ min A B :=
    le_min ((mul_le_mul_of_nonneg_right vL (sq_nonneg a)).trans lh)
      ((mul_le_mul_of_nonneg_right vR (sq_nonneg a)).trans rh)
  have pos : 0≤ min A B := (mul_nonneg (mul_nonneg coeff dp.le) (sq_nonneg a)).trans both
  let F := (1-2*s)*(ratePoly p-ratePoly q)^2+curvaturePoly p-curvaturePoly q
  have x2 : a^2≤x^2 := pow_le_pow_left₀ ap.le xA 2
  change s*(1-s)/x^2*F ≤ 512*min A B/a^5
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (pow_pos xp 2) (pow_pos ap 5)).mpr
  calc
    _ ≤ (s*(1-s)*(256*(p-q)))*a^5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cs coeff) (by positivity)
    _ = (256*(s*(1-s))*a^4)*((p-q)*a) := by ring
    _ ≤ (256*(s*(1-s))*a^4)*(2*d) :=
      mul_le_mul_of_nonneg_left pa (by positivity)
    _ = (512*a^2)*((s*(1-s)*d)*a^2) := by ring
    _ ≤ (512*a^2)*min A B := mul_le_mul_of_nonneg_left both (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right x2 (show 0≤512*min A B by positivity)
      linarith only [h]

#print axioms center_second_upper

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
