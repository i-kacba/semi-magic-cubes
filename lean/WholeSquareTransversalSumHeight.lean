import WholeSquareOuterSpanFloor

/-! A uniform six-gap height estimate using the transverse far line. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalSum.Height

open ResearchClaims WholeSquareMixedResidualHeight WholeSquareOuterSpanFloor

private theorem next_cube {a b : ℤ} (ha : 0<a) (ab : a<b) : 3*a^2 < b^3-a^3 := by
  have p := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone (show a+1≤b by omega)
  nlinarith only [p,ha]

private theorem oriented {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (hp : 0<H) (low : H≤SixGaps.gap g 0) (high : H≤SixGaps.gap g 2) :
    27*H*(verticalSpan g)^4 < SixGaps.gapProduct g := by
  let c := g 2 0
  let x := SixGaps.gap g 0
  let y := SixGaps.gap g 2
  let u := SixGaps.gap (SixGaps.transpose g) 0
  let v := SixGaps.gap (SixGaps.transpose g) 2
  let M := verticalSpan g
  have cp : 0<c := hg.2.1 2 0
  have xp : 0<x := hp.trans_le low
  have yp : 0<y := hp.trans_le high
  have sum : M=x+y := by dsimp [M,x,y,verticalSpan,SixGaps.gap,indexPair]; ring
  have mp : 0<M := sum ▸ add_pos xp yp
  have small : M≤c^3 := by change g 2 0^3-g 0 0^3≤g 2 0^3; have := pow_pos (hg.2.1 0 0) 3; omega
  have ueq : u=g 2 1^3-c^3 := by
    change g 0 1^3-g 0 0^3=g 2 1^3-g 2 0^3; linarith only [AxialSearch.rectangle hg 0 2 0 1]
  have veq : v=g 2 2^3-g 2 1^3 := by
    change g 0 2^3-g 0 1^3=g 2 2^3-g 2 1^3; linarith only [AxialSearch.rectangle hg 0 2 1 2]
  have c1 : c<g 2 1 := hg.2.2.1 2 (by decide : (0:Fin 3)<1)
  have ul : 3*c^2<u := ueq ▸ next_cube cp c1
  have vl : 3*c^2<v := by
    rw [veq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le c1.le 2) (by decide : (0:ℤ)≤3)).trans_lt
      (next_cube (hg.2.1 2 1) (hg.2.2.1 2 (by decide : (1:Fin 3)<2)))
  have d : 0<3*c^2 := by positivity
  have vu : 54*M^2 < u*(u+v)*v := by
    calc 54*M^2 ≤ 54*(c^3)^2 := by gcongr
         _ = (3*c^2)*(3*c^2+3*c^2)*(3*c^2) := by ring
         _ < _ := mul_lt_mul_of_pos_right
           (mul_lt_mul_of_pos_right ul (add_pos d d) |>.trans
             (mul_lt_mul_of_pos_left (add_lt_add ul vl) (d.trans ul))) d |>.trans
             (mul_lt_mul_of_pos_left vl (mul_pos (d.trans ul) (add_pos (d.trans ul) (d.trans vl))))
  have base : H*M≤2*x*y := by
    rw [sum]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show H≤x from low)) yp.le,
      mul_nonneg (sub_nonneg.mpr (show H≤y from high)) xp.le]
  have bound := mul_le_mul_of_nonneg_right base mp.le
  have total : SixGaps.gapProduct g=(x*M*y)*(u*(u+v)*v) := by
    rw [SixGaps.gapProduct,Fin.prod_univ_three,Fin.prod_univ_three]
    change _ = _*((g 0 1^3-g 0 0^3)*((g 0 1^3-g 0 0^3)+(g 0 2^3-g 0 1^3))*(g 0 2^3-g 0 1^3))
    dsimp [x,y,M,verticalSpan,SixGaps.gap,indexPair,SixGaps.transpose]; ring
  rw [total]
  change 27*H*M^4<_
  have step := mul_le_mul_of_nonneg_right bound (show 0≤54*M^2 by positivity)
  have last := mul_lt_mul_of_pos_left vu (mul_pos (mul_pos xp mp) yp)
  linarith only [show 27*H*M^4≤x*M*y*(54*M^2) by nlinarith only [step],last]

theorem span_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    27*minGap g*(maxSpan g)^4<SixGaps.gapProduct g := by
  have p := minGap_pos hg
  have h : minGap g ≤ min (SixGaps.gap (SixGaps.transpose g) 0) (SixGaps.gap (SixGaps.transpose g) 2) :=
    min_le_right _ _
  have v : minGap g ≤ min (SixGaps.gap g 0) (SixGaps.gap g 2) := min_le_left _ _
  unfold maxSpan
  rcases le_total (horizontalSpan g) (verticalSpan g) with d|d
  · rw [max_eq_left d]; exact oriented hg p (v.trans (min_le_left _ _)) (v.trans (min_le_right _ _))
  · rw [max_eq_right d]
    have w := oriented (AxialSearch.transpose_grid hg) p (h.trans (min_le_left _ _)) (h.trans (min_le_right _ _))
    change 27*minGap g*(horizontalSpan g)^4 <
      (∏ s, SixGaps.gap (SixGaps.transpose g) s)*(∏ s, SixGaps.gap g s) at w
    rw [SixGaps.gapProduct,mul_comm (∏ s, SixGaps.gap g s)]
    exact w

theorem height_fortieth {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^40 < (SixGaps.gapProduct g)^3 := by
  let Z := g 2 2
  let a := g 0 0
  let H := minGap g
  let M := maxSpan g
  let Δ := SixGaps.gapProduct g
  have zp : 0<Z := hg.2.1 2 2
  have ap : 0<a := hg.2.1 0 0
  have hp : 0<H := minGap_pos hg
  have mp : 0<M := (minSpan_pos hg).trans_le (minSpan_le_maxSpan g)
  change Z^40<Δ^3
  rcases le_total (2*a) Z with deep|flat
  · have ac : 8*a^3≤Z^3 := by
      simpa only [mul_pow,show (2:ℤ)^3=8 by decide] using
        (pow_le_pow_left₀ (by positivity : 0≤2*a) deep 3)
    have span : 7*Z^3≤16*M := by
      have v : verticalSpan g≤M := le_max_left _ _
      have h : horizontalSpan g≤M := le_max_right _ _
      have s : Z^3-a^3=verticalSpan g+horizontalSpan g := span_sum hg
      linarith only [ac,v,h,s]
    obtain ⟨axis,hh⟩ := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
    have h3 : 600*Z^4<H^3 := hh.trans axis
    have s12 := pow_le_pow_left₀ (show 0≤7*Z^3 by positivity) span 12
    have floor : 27*H*M^4<Δ := span_floor hg
    have f3 := pow_lt_pow_left₀ floor (by positivity : 0≤27*H*M^4) (by decide : 3≠0)
    apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ)<16^12)).mp
    calc 16^12*Z^40 ≤ (27^3*600*7^12)*Z^40 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
         _ = 27^3*(600*Z^4)*(7*Z^3)^12 := by ring
         _ ≤ 27^3*H^3*(16*M)^12 := mul_le_mul (mul_le_mul_of_nonneg_left h3.le (by decide)) s12
           (by positivity) (by positivity)
         _ = 16^12*(27*H*M^4)^3 := by ring
         _ < 16^12*Δ^3 := mul_lt_mul_of_pos_left f3 (by decide)
  · have lo := (WholeSquareMixedDivisors.normalized_minor hg).2
    have mh := (WholeSquareMixedMinor.magnitude_int hg).1
    have a16 : 1024*a^16<Δ := by
      have eq := mul_le_mul_of_nonneg_left lo (show 0≤243*a^16 by positivity)
      change 243*a^16*WholeSquareMixedMinor.minor g<5*Δ at mh
      nlinarith only [eq,mh,pow_pos ap 16]
    have s16 := pow_le_pow_left₀ zp.le flat 16
    have cmp : Z^16<64*Δ := by nlinarith only [s16,a16]
    have cub := pow_lt_pow_left₀ cmp (pow_nonneg zp.le 16) (by decide : 3≠0)
    have n : (9:ℤ)≤Z := WholeSquareSharpAxialGap.nine_le_largest hg
    have z8 : (64:ℤ)^3≤Z^8 := (by norm_num : (64:ℤ)^3≤9^8).trans (pow_le_pow_left₀ (by decide) n 8)
    apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ)<64^3)).mp
    calc 64^3*Z^40 ≤ Z^8*Z^40 := mul_le_mul_of_nonneg_right z8 (by positivity)
         _ = (Z^16)^3 := by ring
         _ < (64*Δ)^3 := cub
         _ = 64^3*Δ^3 := mul_pow _ _ _

theorem thirteenth_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : SixGaps.gapProduct g≤C*(g 2 2)^13) : g 2 2<C^3 := by
  let Z := g 2 2
  have h := (height_fortieth hg).trans_le
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone cap)
  apply (mul_lt_mul_iff_left₀ (pow_pos (hg.2.1 2 2) 39)).mp
  change Z*Z^39<C^3*Z^39
  calc Z*Z^39=Z^40 := by ring
       _ < (C*Z^13)^3 := h
       _ = C^3*Z^39 := by ring

/-- The diagonal of the additive layout is one of the six transversals. -/
theorem sum_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 0 0^3+g 1 1^3+g 2 2^3)^40<3^40*(SixGaps.gapProduct g)^9 := by
  let Z := g 2 2
  let Δ := SixGaps.gapProduct g
  let S := g 0 0^3+g 1 1^3+g 2 2^3
  have sp : 0<S := add_pos (add_pos (pow_pos (hg.2.1 0 0) 3) (pow_pos (hg.2.1 1 1) 3)) (pow_pos (hg.2.1 2 2) 3)
  have cap (i : Fin 3) : (g i i)^3≤Z^3 :=
    (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
      (((hg.2.2.1 i).monotone (Fin.le_last i)).trans ((hg.2.2.2.1 2).monotone (Fin.le_last i)))
  have top : S≤3*Z^3 := by dsimp [S]; linarith only [cap 0,cap 1]
  have low := pow_lt_pow_left₀ (height_fortieth hg) (pow_nonneg (hg.2.1 2 2).le _) (by decide : 3≠0)
  calc S^40 ≤ (3*Z^3)^40 := pow_le_pow_left₀ sp.le top _
       _ = 3^40*(Z^40)^3 := by ring
       _ < 3^40*(Δ^3)^3 := mul_lt_mul_of_pos_left low (by decide)
       _ = 3^40*Δ^9 := by ring

/-- In particular, a degree-eleven bound for the determinant residual would
give an absolute cutoff. -/
theorem determinant_residual {g : Grid ℤ} (hg : SortedRootGrid g) {m R : ℤ} (mp : 0 < m)
    (divisor : m∣(Matrix.of g).det) (factor : SixGaps.gapProduct g=m*R) :
    (g 2 2)^100<R^9 := by
  let Z := g 2 2
  let Δ := SixGaps.gapProduct g
  have a := pow_lt_pow_left₀ (height_fortieth hg) (pow_nonneg (hg.2.1 2 2).le _) (by decide : 5≠0)
  have b := pow_lt_pow_left₀ (WholeSquareUniformGap.residual_sixth hg mp divisor factor)
    (pow_nonneg (ResidualGapProduct.gapProduct_pos hg).le _) (by decide : 3≠0)
  have chain : (Z^100)^2<(R^9)^2 := by
    calc (Z^100)^2=(Z^40)^5 := by ring
         _ < (Δ^3)^5 := a
         _ = (Δ^5)^3 := by ring
         _ < (R^6)^3 := b
         _ = (R^9)^2 := by ring
  have rp : 0<R := by
    have d := ResidualGapProduct.gapProduct_pos hg
    rw [factor] at d
    exact pos_of_mul_pos_right d mp.le
  exact lt_of_not_ge (fun he => chain.not_ge (pow_le_pow_left₀ (pow_pos rp 9).le he 2))

#print axioms sum_height
#print axioms determinant_residual
#print axioms span_floor
#print axioms height_fortieth
#print axioms thirteenth_cutoff

end OMA.SemiMagicCubes.WholeSquareTransversalSum.Height
