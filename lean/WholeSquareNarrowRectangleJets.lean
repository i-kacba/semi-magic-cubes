import WholeSquareNarrowSpan
import WholeSquareCoupledSecants
import WholeSquareShallowMixed

/-! Integral second corrections at the least root and a diagonal loss in the narrow range. -/
namespace OMA.SemiMagicCubes.WholeSquareNarrowRectangleJets

open ResearchClaims WholeSquareMixedMinor WholeSquareOuterSpanFloor

/-- The leading bilinear correction and the next, cubically defined, integral remainder. -/
theorem displaced_cube {a x y w : ℤ}
    (hc : a^3+(a+w)^3=(a+x)^3+(a+y)^3) :
    let d := x+y-w
    w^3-x^3-y^3 = 3*a*(a*d-2*x*y+2*(x+y)*d-d^2) := by
  dsimp
  linear_combination hc

/-- Subtracting the ordinary quadratic secant cancels the leading bilinear term.
The squared remainder isolates the disparity of the two perpendicular root steps. -/
theorem second_correction {a x y w : ℤ}
    (hc : a^3+(a+w)^3=(a+x)^3+(a+y)^3) :
    let d := x+y-w
    let b := 2*x*y-d*(x+y)
    let q := (a+x)^2+(a+y)^2-a^2-(a+w)^2
    b-q = d*w-2*(a*d-2*x*y+2*(x+y)*d-d^2) ∧
      3*(b-q)*(b+q) = 3*d^2*(x-y)^2+d^4 := by
  dsimp
  constructor
  · ring
  · linear_combination 4*(x+y-w)*hc

private theorem even_square_secant {a b c d : ℤ} (hc : a^3+d^3=b^3+c^3) :
    (2 : ℤ) ∣ b^2+c^2-a^2-d^2 := by
  obtain ⟨u,v,hu,hv,_⟩ := edge_product_norm a b c d hc
  exact ⟨v,hv⟩

/-- A completed rectangle of small aspect forces a diagonal gap or a large product
of its two near-corner ordinary steps. This uses the integer second correction. -/
theorem rectangle_diagonal_floor {a x y w : ℤ} (ap : 0<a) (xp : 0<x) (yp : 0<y)
    (xw : x<w) (yw : y<w) (narrow : 4*(x+y)≤a)
    (hc : a^3+(a+w)^3=(a+x)^3+(a+y)^3) :
    15*a^4 < 12*a^2*(x*y)*(x-y)^2+16*(x*y)^3 := by
  let d := x+y-w
  let b := 2*x*y-d*(x+y)
  let q := (a+x)^2+(a+y)^2-a^2-(a+w)^2
  have total : (a+x)+(a+y)-a-(a+w)=d := by dsimp [d]; ring
  have dp : 0<d := by rw [← total]; exact mixed_difference_pos _ _ _ _ ap (by omega) (by omega) hc
  have six : 6 ∣ d := total ▸ six_dvd_mixed_difference _ _ _ _ hc
  have d6 := Int.le_of_dvd dp six
  have dx : d<x := by dsimp [d]; omega
  have dy : d<y := by dsimp [d]; omega
  have large : 4≤x*y := by nlinarith only [mul_nonneg (show 0≤x-2 by omega) (show 0≤y-2 by omega),dx,dy,d6,show 2≤x by omega,show 2≤y by omega]
  have prod : 0<x*y := mul_pos xp yp
  have dw : (a+w)*d<2*(x*y) := by
    have h := WholeSquareCoupledSecants.rectangle_mixed_upper (a := a)
      (b := a+x) (c := a+y) (Z := a+w) ap (by omega) (by omega) (by omega) hc
    rw [total,show a+x-a=x by ring,show a+y-a=y by ring] at h
    exact h
  have da : a*d<2*(x*y) := (mul_le_mul_of_nonneg_right (by omega) dp.le).trans_lt dw
  have bnd : 3*(x*y)<2*b := by
    change 3*(x*y)<2*(2*x*y-d*(x+y))
    nlinarith only [da,mul_le_mul_of_nonneg_left narrow dp.le]
  have qp : 0<q := by
    dsimp [q]
    rcases le_total x y with h | h
    · exact mixed_square_difference_pos a _ _ (a+w) ap (by omega) (by omega) (by omega) hc
    · rw [add_comm ((a+x)^2) ((a+y)^2)]
      exact mixed_square_difference_pos a _ _ (a+w) ap (by omega) (by omega) (by omega) (by linarith only [hc])
  have fact : 3*(b-q)*(b+q)=3*d^2*(x-y)^2+d^4 := (second_correction hc).2
  have bq : 0<b-q := by
    have ff : 0 < (b-q)*(3*(b+q)) := by
      nlinarith only [fact,pow_pos dp 4,mul_nonneg (sq_nonneg d) (sq_nonneg (x-y))]
    exact pos_of_mul_pos_left ff (by linarith only [bnd,prod,qp])
  have qev : (2 : ℤ) ∣ q := even_square_secant hc
  have bev : (2 : ℤ) ∣ b := by
    obtain ⟨k,hk⟩ := six
    refine ⟨x*y-3*k*(x+y),?_⟩
    dsimp [b]
    rw [hk]
    ring
  have two : 2≤b-q := Int.le_of_dvd bq (dvd_sub bev qev)
  have lower : 15*(x*y) ≤ 3*(b-q)*(b+q) := by
    nlinarith only [bnd,large,mul_nonneg (show 0≤b-q-2 by omega) (show 0≤b+q-2 by omega)]
  have sq : (a*d)^2 < (2*(x*y))^2 := pow_lt_pow_left₀ da (by positivity) (by decide)
  have fourth : (a*d)^4 < (2*(x*y))^4 := pow_lt_pow_left₀ da (by positivity) (by decide)
  have tail : 15*(x*y)*a^4 < (x*y)*(12*a^2*(x*y)*(x-y)^2+16*(x*y)^3) := by
    calc
      _ ≤ (3*(b-q)*(b+q))*a^4 := mul_le_mul_of_nonneg_right lower (by positivity)
      _ = (3*a^2*(x-y)^2)*(a*d)^2+(a*d)^4 := by rw [fact]; ring
      _ < (3*a^2*(x-y)^2)*(2*(x*y))^2+(2*(x*y))^4 :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left sq.le
          (mul_nonneg (by positivity) (sq_nonneg (x-y)))) fourth
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left (show (x*y)*(15*a^4) < _ by nlinarith only [tail]) prod.le

/-- The four anchored rectangles have the same second-correction test.
A chart with a small step product needs a large ordinary diagonal separation. -/
theorem grid_diagonal_floor {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3}
    (hi : 0 < i) (hj : 0 < j)
    (narrow : 4*((g i 0-g 0 0)+(g 0 j-g 0 0))≤g 0 0) :
    let a := g 0 0
    let x := g i 0-a
    let y := g 0 j-a
    15*a^4 < 12*a^2*(x*y)*(x-y)^2+16*(x*y)^3 := by
  dsimp
  apply rectangle_diagonal_floor (w := g i j-g 0 0) (hg.2.1 0 0)
    (sub_pos.mpr (hg.2.2.2.1 0 hi)) (sub_pos.mpr (hg.2.2.1 0 hj))
    (sub_lt_sub_right (hg.2.2.1 i hj) _) (sub_lt_sub_right (hg.2.2.2.1 j hi) _) narrow
  simp only [add_sub_cancel]
  linarith only [hg.2.2.2.2 i j]

/-- Remove the axial product relaxation without discarding the separation
of the two transverse root steps. -/
theorem full_width_with_diagonal {g : Grid ℤ} (hg : SortedRootGrid g) :
    let a := g 0 0
    let Z := g 2 2
    let r := g 2 0-g 0 2
    8957952*a^16 < 5*((Z^3-a^3)^2-9*a^4*r^2)^3 := by
  let a := g 0 0
  let Z := g 2 2
  let b := g 2 0
  let c := g 0 2
  let U := verticalSpan g
  let V := horizontalSpan g
  have ap : 0<a := hg.2.1 0 0
  have ab : a≤b := (hg.2.2.2.1 0 (by decide : (0:Fin 3)<2)).le
  have ac : a≤c := (hg.2.2.1 0 (by decide : (0:Fin 3)<2)).le
  have aa : a^2≤b^2 := pow_le_pow_left₀ ap.le ab 2
  have bb : a^2≤c^2 := pow_le_pow_left₀ ap.le ac 2
  have cc : a^2≤b*c := by simpa [pow_two] using (mul_le_mul ab ac ap.le (ap.le.trans ab))
  have norm : 3*a^2≤b^2+b*c+c^2 := by linarith only [aa,bb,cc]
  have ds : 9*a^4*(b-c)^2≤(U-V)^2 := calc
    _ = (3*a^2)^2*(b-c)^2 := by ring
    _ ≤ (b^2+b*c+c^2)^2*(b-c)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) norm 2) (sq_nonneg _)
    _ = _ := by dsimp [U,V,verticalSpan,horizontalSpan,b,c]; ring
  have hs : Z^3-a^3=U+V := span_sum hg
  have budget : 4*(U*V)≤(Z^3-a^3)^2-9*a^4*(b-c)^2 := by
    rw [hs]
    nlinarith only [ds]
  have base : 139968*a^16<5*(U*V)^3 := by
    dsimp [a,U,V]
    rw [mul_comm (verticalSpan g)]
    exact WholeSquareNarrowSpan.span_product_floor hg
  change 8957952*a^16 < 5*((Z^3-a^3)^2-9*a^4*(b-c)^2)^3
  have cube := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).monotone budget
  nlinarith only [cube,base]

private theorem gap_loss_parts {u r v s : ℤ} (up : 0<u) (rp : 0<r) (vp : 0<v) (sp : 0<s) :
    let H := (u+r)+(v+s)
    let L := 1024*(u*r*(u+r))*(v*s*(v+s))
    L≤H^4*(H^2-((u+r)-(v+s))^2) ∧
      L≤H^4*(H^2-(u-r)^2) ∧ L≤H^4*(H^2-(v-s)^2) := by
  let U := u+r
  let V := v+s
  let H := U+V
  let L := 1024*(u*r*U)*(v*s*V)
  have pu : 0<U := add_pos up rp
  have pv : 0<V := add_pos vp sp
  have pH : 0<H := add_pos pu pv
  have UV : 0<U*V := mul_pos pu pv
  have bpos : 0≤4*u*r := by positivity
  have cpos : 0≤4*v*s := by positivity
  have b : 4*u*r≤U^2 := by dsimp [U]; nlinarith only [sq_nonneg (u-r)]
  have c : 4*v*s≤V^2 := by dsimp [V]; nlinarith only [sq_nonneg (v-s)]
  have a : 4*(U*V)≤H^2 := by dsimp [H]; nlinarith only [sq_nonneg (U-V)]
  have A : L≤H^4*(H^2-(U-V)^2) := calc
    L = (4*(U*V))*(4*u*r)*(4*v*s)*16 := by dsimp [L]; ring
    _ ≤ (4*(U*V))*U^2*V^2*16 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left b (by positivity))
        c cpos (by positivity)) (by decide)
    _ = (4*(U*V))*(4*(U*V))^2 := by ring
    _ ≤ (4*(U*V))*(H^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) a 2) (by positivity)
    _ = _ := by dsimp [H]; ring
  have side {x y W Q : ℤ} (w : W=x+y) (pw : 0<W) (pq : 0<Q)
      (h : H=W+Q) (hL : L*W^2≤(4*(W*Q))^3*(4*x*y)) (xy : 0≤4*x*y) :
      L≤H^4*(H^2-(x-y)^2) := by
    have a' : 4*(W*Q)≤H^2 := by rw [h]; nlinarith only [sq_nonneg (W-Q)]
    have smaller : W^2≤H^2 := pow_le_pow_left₀ pw.le (by linarith only [h,pq]) 2
    have cmp : H^2*(4*x*y)≤W^2*(H^2-(x-y)^2) := by
      rw [show 4*x*y=W^2-(x-y)^2 by rw [w]; ring]
      nlinarith only [mul_nonneg (sub_nonneg.mpr smaller) (sq_nonneg (x-y))]
    apply le_of_mul_le_mul_right _ (pow_pos pw 2)
    calc
      L*W^2 ≤ (4*(W*Q))^3*(4*x*y) := hL
      _ ≤ (H^2)^3*(4*x*y) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) a' 3) xy
      _ = H^4*(H^2*(4*x*y)) := by ring
      _ ≤ H^4*(W^2*(H^2-(x-y)^2)) := mul_le_mul_of_nonneg_left cmp (by positivity)
      _ = _ := by ring
  have B : L≤H^4*(H^2-(u-r)^2) := by
    apply side (W := U) (Q := V) rfl pu pv rfl _ bpos
    calc
      L*U^2 = (64*(U^3*V)*(4*u*r))*(4*v*s) := by dsimp [L]; ring
      _ ≤ (64*(U^3*V)*(4*u*r))*V^2 := mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by ring
  have C : L≤H^4*(H^2-(v-s)^2) := by
    apply side (W := V) (Q := U) rfl pv pu (add_comm U V) _ cpos
    calc
      L*V^2 = (64*(V^3*U)*(4*v*s))*(4*u*r) := by dsimp [L]; ring
      _ ≤ (64*(V^3*U)*(4*v*s))*U^2 := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  exact ⟨A,B,C⟩

/-- All three axial imbalances limit the six-gap product simultaneously. -/
theorem shared_gap_loss {u r v s : ℤ} (up : 0<u) (rp : 0<r) (vp : 0<v) (sp : 0<s) :
    let H := (u+r)+(v+s)
    9216*(u*r*(u+r))*(v*s*(v+s)) ≤ H^4*(9*H^2-4*(u-v)^2) := by
  let U := u+r
  let V := v+s
  let H := U+V
  obtain ⟨A,B,C⟩ := gap_loss_parts up rp vp sp
  have bound : 4*(u-v)^2≤3*((U-V)^2+(u-r)^2+(v-s)^2) := by
    dsimp [U,V]
    nlinarith only [sq_nonneg ((u+r-(v+s))-(u-r)),
      sq_nonneg ((u+r-(v+s))+(v-s)),sq_nonneg ((u-r)+(v-s))]
  have cost := mul_le_mul_of_nonneg_left bound (show 0≤H^4 by positivity)
  change 9216*(u*r*U)*(v*s*V) ≤ H^4*(9*H^2-4*(u-v)^2)
  linarith only [A,B,C,cost]

/-- The closest two axial roots contribute a penalty to the full determinant
bound via all three imbalances, even if the outer spans are nearly equal. -/
theorem full_width_with_inner_diagonal {g : Grid ℤ} (hg : SortedRootGrid g) :
    let a := g 0 0
    let H := g 2 2^3-a^3
    80621568*a^16 < 5*H^4*(9*H^2-36*a^4*(g 1 0-g 0 1)^2) := by
  let a := g 0 0
  let H := g 2 2^3-a^3
  let u := WholeSquareDeterminantLattices.lowerGap (SixGaps.transpose g)
  let r := WholeSquareDeterminantLattices.upperGap (SixGaps.transpose g)
  let v := WholeSquareDeterminantLattices.lowerGap g
  let s := WholeSquareDeterminantLattices.upperGap g
  let b := g 1 0
  let c := g 0 1
  have ap : 0<a := hg.2.1 0 0
  have ab : a≤b := (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)).le
  have ac : a≤c := (hg.2.2.1 0 (by decide : (0:Fin 3)<1)).le
  have cm := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have up : 0<u := sub_pos.mpr (cm (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have rp : 0<r := sub_pos.mpr (cm (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2)))
  have vp : 0<v := sub_pos.mpr (cm (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))
  have sp : 0<s := sub_pos.mpr (cm (hg.2.2.1 0 (by decide : (1:Fin 3)<2)))
  have hH : H=(u+r)+(v+s) := by
    have h := span_sum hg
    dsimp [H,a,u,r,v,s,WholeSquareDeterminantLattices.lowerGap,
      WholeSquareDeterminantLattices.upperGap,SixGaps.transpose]
    unfold verticalSpan horizontalSpan at h
    linarith only [h]
  have hD : SixGaps.gapProduct g = (u*r*(u+r))*(v*s*(v+s)) :=
    (WholeSquareSpectralSmithOverlap.grid_lines hg).2.2.trans (by
      unfold WholeSquareSpectralSmithOverlap.shapeProduct
      ring)
  have f := shared_gap_loss up rp vp sp
  dsimp only at f
  rw [← hH] at f
  have lo : 243*a^16*36 < 5*SixGaps.gapProduct g :=
    (mul_le_mul_of_nonneg_left (WholeSquareMixedDivisors.normalized_minor hg).2 (by positivity)).trans_lt
      (magnitude_int hg).1
  have it : 80621568*a^16<5*H^4*(9*H^2-4*(u-v)^2) := by
    rw [hD] at lo
    nlinarith only [lo,f]
  have aa : a^2≤b^2 := pow_le_pow_left₀ ap.le ab 2
  have bb : a^2≤c^2 := pow_le_pow_left₀ ap.le ac 2
  have cc : a^2≤b*c := by simpa [pow_two] using (mul_le_mul ab ac ap.le (ap.le.trans ab))
  have norm : 3*a^2≤b^2+b*c+c^2 := by linarith only [aa,bb,cc]
  have ds : 9*a^4*(b-c)^2≤(u-v)^2 := calc
    _ = (3*a^2)^2*(b-c)^2 := by ring
    _ ≤ (b^2+b*c+c^2)^2*(b-c)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) norm 2) (sq_nonneg _)
    _ = _ := by dsimp [u,v,WholeSquareDeterminantLattices.lowerGap,SixGaps.transpose,b,c]; ring
  change 80621568*a^16 < 5*H^4*(9*H^2-36*a^4*(b-c)^2)
  exact it.trans_le (mul_le_mul_of_nonneg_left (by linarith only [ds]) (by positivity))

private theorem cube_step {a x : ℤ} (ap : 0 ≤ a) (xp : 0 ≤ x) :
    3*a^2*x ≤ (a+x)^3-a^3 := by
  nlinarith only [pow_nonneg xp 3,mul_nonneg ap (sq_nonneg x)]

/-- The second rectangle correction and the full mixed minor give an
additive improvement in the sixth-power width bound throughout the shallow range. -/
theorem full_shallow_refinement {g : Grid ℤ} (hg : SortedRootGrid g)
    (shallow : 8*(g 2 2-g 0 0)≤g 0 0) :
    let a := g 0 0
    let H := g 2 2^3-a^3
    8957952*a^16 + 180*a^10*H^2 < 5*H^6 := by
  let a := g 0 0
  let Z := g 2 2
  let x := g 1 0-a
  let y := g 0 1-a
  let H := Z^3-a^3
  let P := x*y
  let u := WholeSquareDeterminantLattices.lowerGap (SixGaps.transpose g)
  let r := WholeSquareDeterminantLattices.upperGap (SixGaps.transpose g)
  let v := WholeSquareDeterminantLattices.lowerGap g
  let s := WholeSquareDeterminantLattices.upperGap g
  let L := 1024*(u*r*(u+r))*(v*s*(v+s))
  have ap : 0<a := hg.2.1 0 0
  have zp : 0<Z := hg.2.1 2 2
  have cm := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have h01 : (0:Fin 3)<1 := by decide
  have h12 : (1:Fin 3)<2 := by decide
  have h02 : (0:Fin 3)<2 := by decide
  have xp : 0<x := sub_pos.mpr (hg.2.2.2.1 0 h01)
  have yp : 0<y := sub_pos.mpr (hg.2.2.1 0 h01)
  have xZ : x≤Z-a := sub_le_sub_right ((hg.2.2.2.1 0 h12).trans
    (hg.2.2.1 2 h02)).le _
  have yZ : y≤Z-a := sub_le_sub_right ((hg.2.2.1 0 h12).trans
    (hg.2.2.2.1 2 h02)).le _
  have pp : 0<P := mul_pos xp yp
  have up : 0<u := sub_pos.mpr (cm (hg.2.2.2.1 0 h01))
  have rp : 0<r := sub_pos.mpr (cm (hg.2.2.2.1 0 h12))
  have vp : 0<v := sub_pos.mpr (cm (hg.2.2.1 0 h01))
  have sp : 0<s := sub_pos.mpr (cm (hg.2.2.1 0 h12))
  have hH : H=(u+r)+(v+s) := by
    have h := span_sum hg
    dsimp [H,Z,a,u,r,v,s,WholeSquareDeterminantLattices.lowerGap,
      WholeSquareDeterminantLattices.upperGap,SixGaps.transpose]
    unfold verticalSpan horizontalSpan at h
    linarith only [h]
  have hD : 1024*SixGaps.gapProduct g=L := by
    rw [(WholeSquareSpectralSmithOverlap.grid_lines hg).2.2]
    dsimp [L,WholeSquareSpectralSmithOverlap.shapeProduct,u,r,v,s]
    ring
  have hp : 0<H := hH.symm ▸ add_pos (add_pos up rp) (add_pos vp sp)
  have lo : 8957952*a^16 < 5*L := by
    have h := (mul_le_mul_of_nonneg_left (WholeSquareMixedDivisors.normalized_minor hg).2
      (show 0≤243*a^16 by positivity)).trans_lt (magnitude_int hg).1
    nlinarith only [h,hD]
  change 8957952*a^16+180*a^10*H^2 < 5*H^6
  by_cases shell : 50000*H^6 ≤ 10001*8957952*a^16
  · obtain ⟨_,h₂,h₃⟩ := gap_loss_parts up rp vp sp
    have square_le {t : ℤ} (ht : L≤H^4*(H^2-t^2)) : 100*t≤H := by
      have le : 10000*t^2≤H^2 := by
        apply le_of_mul_le_mul_left _ (pow_pos hp 4)
        nlinarith only [ht,lo,shell,mul_nonneg (pow_nonneg hp.le 4) (sq_nonneg t)]
      by_contra! h
      have sq := pow_lt_pow_left₀ h hp.le (show 2≠0 by decide)
      nlinarith only [le,sq]
    have hb : 100*(u-r)≤H := square_le (by rw [hH]; exact h₂)
    have hc : 100*(v-s)≤H := square_le (by rw [hH]; exact h₃)
    have uv : 100*(u+v)≤51*H := by linarith only [hH,hb,hc]
    have ku : 3*a^2*x≤u := by
      have h := cube_step ap.le xp.le
      rwa [show a+x=g 1 0 by dsimp [x]; ring] at h
    have kv : 3*a^2*y≤v := by
      have h := cube_step ap.le yp.le
      rwa [show a+y=g 0 1 by dsimp [y]; ring] at h
    have f : 36*a^4*P≤(u+v)^2 := by
      have p := mul_le_mul_of_nonneg_left (show 4*P≤(x+y)^2 by dsimp [P]; nlinarith only [sq_nonneg (x-y)])
        (show 0≤(3*a^2)^2 by positivity)
      have q := pow_le_pow_left₀ (show 0≤3*a^2*(x+y) by positivity)
        (show 3*a^2*(x+y)≤u+v by linarith only [ku,kv]) 2
      nlinarith only [p,q]
    have narrowed : 4*P^3≤3*a^4 := by
      have hb : H^6≤1792000*a^16 := by nlinarith only [shell,pow_nonneg ap.le 16]
      have h := pow_le_pow_left₀ (show 0≤36*a^4*P by positivity) f 3
      have q := pow_le_pow_left₀ (show 0≤100*(u+v) by positivity) uv 6
      have key : (100:ℤ)^6*36^3*a^12*P^3≤51^6*1792000*a^16 := by
        have h' := mul_le_mul_of_nonneg_left h (show 0≤(100:ℤ)^6 by norm_num)
        have hb' := mul_le_mul_of_nonneg_left hb (show 0≤(51:ℤ)^6 by norm_num)
        nlinarith only [h',q,hb']
      have key' : (100:ℤ)^6*36^3*a^12*(4*P^3)≤100^6*36^3*a^12*(3*a^4) := by
        have num : (4:ℤ)*51^6*1792000≤3*100^6*36^3 := by norm_num
        nlinarith only [key,mul_le_mul_of_nonneg_right num (pow_nonneg ap.le 16)]
      exact le_of_mul_le_mul_left key' (by positivity)
    have narrow : 4*(x+y)≤a := by change 8*(Z-a)≤a at shallow; omega
    have diag := grid_diagonal_floor hg h01 h01 narrow
    change 15*a^4<12*a^2*P*(x-y)^2+16*P^3 at diag
    have new : a^2<4*P*(x-y)^2 := by
      apply lt_of_mul_lt_mul_left (a := 3*a^2) _ (by positivity)
      nlinarith only [diag,narrowed]
    have uvH : u+v≤H := by linarith only [hH,rp,sp]
    have fH := f.trans (pow_le_pow_left₀ (add_nonneg up.le vp.le) uvH 2)
    have new' : 9*a^6<H^2*(x-y)^2 := by
      have l := mul_lt_mul_of_pos_left new (show 0<9*a^4 by positivity)
      have h := mul_le_mul_of_nonneg_right fH (sq_nonneg (x-y))
      nlinarith only [l,h]
    have outer := full_width_with_inner_diagonal hg
    change 80621568*a^16<5*H^4*(9*H^2-36*a^4*(g 1 0-g 0 1)^2) at outer
    have e : x-y=g 1 0-g 0 1 := by dsimp [x,y]; ring
    rw [←e] at outer
    have gain := mul_lt_mul_of_pos_left new' (show 0<20*H^2*a^4 by positivity)
    nlinarith only [outer,gain]
  · have Hcap : H≤a^3 := by
      change 8*(Z-a)≤a at shallow
      have p := pow_le_pow_left₀ (show 0≤8*Z by positivity) (show 8*Z≤9*a by omega) 3
      change Z^3-a^3≤a^3
      nlinarith only [p,pow_nonneg ap.le 3]
    have H2 := pow_le_pow_left₀ hp.le Hcap 2
    have extra := mul_le_mul_of_nonneg_left H2 (show 0≤180*a^10 by positivity)
    nlinarith only [extra,not_le.mp shell,pow_nonneg ap.le 16]

/-- The mixed difference with southwest corner at the least root. -/
def corner (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  g i 0+g 0 j-g 0 0-g i j

/-- The three marked corner differences determine a rational approximation
to the fourth, and obtain its exact reduced denominator by a gcd. -/
theorem corner_minor (g : Grid ℤ) :
    corner g 2 2*corner g 1 1-corner g 2 1*corner g 1 2 = minor g := by
  simp only [corner,minor,m,show (0 : Fin 2).castSucc=0 from rfl,
    show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
    show (1 : Fin 2).succ=2 from rfl]
  ring

/-- Reduced denominator of the determinant-zero prediction for the corner
through the centre. It is computed from the eight exterior roots alone. -/
def predictionDen (g : Grid ℤ) : ℤ :=
  corner g 2 2 / (Int.gcd (corner g 2 2) (corner g 2 1*corner g 1 2) : ℤ)

theorem predictionDen_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (shallow : 2*g 2 2≤3*g 0 0) :
    let a := g 0 0
    let Z := g 2 2
    Z^3 < 5840*predictionDen g*((g 2 0-a)*(g 0 2-a))^2 := by
  let a := g 0 0
  let Z := g 2 2
  let T := corner g 2 2
  let K := minor g
  let N := corner g 2 1*corner g 1 2
  let G : ℤ := Int.gcd T N
  let P := (g 2 0-a)*(g 0 2-a)
  let B := predictionDen g
  have zp : 0<Z := hg.2.1 2 2
  have tp : 0<T := mixed_difference_pos _ _ _ _ (hg.2.1 0 0)
    (hg.2.2.2.1 0 (by decide : (0 : Fin 3) < 2))
    (hg.2.2.1 0 (by decide : (0 : Fin 3) < 2))
    (by linarith only [hg.2.2.2.2 2 2])
  have hTG : G ∣ T := Int.gcd_dvd_left T N
  have hNG : G ∣ N := Int.gcd_dvd_right T N
  have hGK : G ∣ K := by
    change G ∣ minor g
    rw [← corner_minor]
    exact dvd_sub (dvd_mul_of_dvd_left hTG _) hNG
  have gp : 0<G := by dsimp [G]; exact_mod_cast Int.gcd_pos_of_ne_zero_left N tp.ne'
  have mulBG : B*G=T := Int.ediv_mul_cancel hTG
  have bp : 0<B := pos_of_mul_pos_left (mulBG.symm ▸ tp) gp.le
  have ge : G≤K := Int.le_of_dvd (minor_pos_int hg) hGK
  have shallow' : Z*K < 1460*T^3 := by
    simpa [Z,K,T,corner,WholeSquareMixedHeight.outer,add_comm] using
      WholeSquareShallowMixed.height_strong hg shallow
  have near : Z*T<2*P := by
    have h := WholeSquareCoupledSecants.rectangle_mixed_upper (a := g 0 0)
      (b := g 2 0) (c := g 0 2) (Z := g 2 2) (hg.2.1 0 0)
      (hg.2.2.2.1 0 (by decide)) (hg.2.2.1 0 (by decide))
      (hg.2.2.1 2 (by decide)) (by linarith only [hg.2.2.2.2 2 2])
    exact h
  have one : Z<1460*B*T^2 := by
    apply lt_of_mul_lt_mul_right (a := G) _ gp.le
    calc
      Z*G ≤ Z*K := mul_le_mul_of_nonneg_left ge zp.le
      _ < 1460*T^3 := shallow'
      _ = (1460*B*T^2)*G := by rw [←mulBG]; ring
  change Z^3 < 5840*B*P^2
  calc
    Z^3 = Z*Z^2 := by ring
    _ < (1460*B*T^2)*Z^2 := mul_lt_mul_of_pos_right one (pow_pos zp 2)
    _ = (1460*B)*(Z*T)^2 := by ring
    _ ≤ (1460*B)*(2*P)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) near.le 2) (by positivity)
    _ = _ := by ring

/-- Two arrays with the same eight exterior roots give the same obstruction
to completing the centre. No cube equation is needed at the missing cell.
Each complete rectangle can also be tested by `rectangle_diagonal_floor`. -/
theorem no_completion_of_small_prediction {g h : Grid ℤ}
    (same : ∀ i j, (i,j)≠(1,1) → h i j=g i j)
    (shallow : 2*g 2 2≤3*g 0 0)
    (small : 5840*predictionDen g*((g 2 0-g 0 0)*(g 0 2-g 0 0))^2≤(g 2 2)^3) :
    ¬ SortedRootGrid h := by
  intro hh
  have read (i j : Fin 3) (hne : (i,j)≠(1,1)) := same i j hne
  have h00 := read 0 0 (by decide)
  have h01 := read 0 1 (by decide)
  have h02 := read 0 2 (by decide)
  have h10 := read 1 0 (by decide)
  have h12 := read 1 2 (by decide)
  have h20 := read 2 0 (by decide)
  have h21 := read 2 1 (by decide)
  have h22 := read 2 2 (by decide)
  have new : 2*h 2 2≤3*h 0 0 := by rwa [h22,h00]
  have loose := predictionDen_floor hh new
  dsimp only at loose
  simp only [predictionDen,corner,h00,h01,h02,h10,h12,h20,h21,h22] at loose small
  exact (not_lt_of_ge small) loose

#print axioms displaced_cube
#print axioms second_correction
#print axioms rectangle_diagonal_floor
#print axioms grid_diagonal_floor
#print axioms full_width_with_diagonal
#print axioms shared_gap_loss
#print axioms full_width_with_inner_diagonal
#print axioms full_shallow_refinement
#print axioms corner_minor
#print axioms predictionDen_floor
#print axioms no_completion_of_small_prediction

end OMA.SemiMagicCubes.WholeSquareNarrowRectangleJets
