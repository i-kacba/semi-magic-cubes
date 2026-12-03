import WholeSquareReverseRowConjugateControl

/-! The conjugate bound for the actual reduced parameters on a full axis. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseRowConjugate
open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareReverseRowHeight

def lowerRatio (a b : ℤ) : ℤ := a/(Int.gcd a b : ℤ)
def upperRatio (a b : ℤ) : ℤ := b/(Int.gcd a b : ℤ)

def firstWidth (g : Grid ℤ) (i : I) := g i 1-g i 0
def outerWidth (g : Grid ℤ) (i : I) := g i 2-g i 0
def firstCubeGap (g : Grid ℤ) := (g 2 1)^3-(g 2 0)^3
def outerCubeGap (g : Grid ℤ) := (g 2 2)^3-(g 2 0)^3

def reverseQuotient (g : Grid ℤ) (i : I) : ℤ :=
  let L := lowerRatio (firstCubeGap g) (outerCubeGap g)
  let K := upperRatio (firstCubeGap g) (outerCubeGap g)
  let m := lowerRatio (firstWidth g i) (outerWidth g i)
  let n := upperRatio (firstWidth g i) (outerWidth g i)
  endpointFactor K L m n / coefficientContent K L m n

def axisQuotientProduct (g : Grid ℤ) :=
  reverseQuotient g 0*reverseQuotient g 1*reverseQuotient g 2

private theorem ratio_params {a b : ℤ} (ap : 0 < a) (ab : a < b) :
    let d : ℤ := Int.gcd a b
    let m := lowerRatio a b
    let n := upperRatio a b
    0 < d ∧ 0 < m ∧ m < n ∧ IsCoprime m n ∧ a=d*m ∧ b=d*n := by
  let d : ℤ := Int.gcd a b
  let m := lowerRatio a b
  let n := upperRatio a b
  have gp := Int.gcd_pos_of_ne_zero_left b ap.ne'
  have dp : 0 < d := by dsimp [d]; exact_mod_cast gp
  have hd : d*m=a := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have he : d*n=b := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have mp : 0 < m := pos_of_mul_pos_right (by rw [hd]; exact ap) dp.le
  exact ⟨dp,mp,(mul_lt_mul_iff_right₀ dp).mp (by rwa [hd,he]),
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd gp),hd.symm,he.symm⟩

private theorem actual_line {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    ∃ T : Line g,T.r=i ∧ 0 < T.a 2 ∧ 0 < reverseQuotient g i ∧
      (T.a 2)^3 < 9*(reverseQuotient g i)^2 := by
  let s : ℤ := Int.gcd (firstWidth g i) (outerWidth g i)
  let m := lowerRatio (firstWidth g i) (outerWidth g i)
  let n := upperRatio (firstWidth g i) (outerWidth g i)
  let h : ℤ := Int.gcd (firstCubeGap g) (outerCubeGap g)
  let L := lowerRatio (firstCubeGap g) (outerCubeGap g)
  let K := upperRatio (firstCubeGap g) (outerCubeGap g)
  have ord (j k : I) (jk : j<k) := hg.2.2.1 i jk
  have fa : 0 < firstWidth g i := sub_pos.mpr (ord 0 1 (by decide))
  have fb : firstWidth g i < outerWidth g i := sub_lt_sub_right (ord 1 2 (by decide)) _
  obtain ⟨sp,mp,mn,_,first,outer⟩ := ratio_params fa fb
  change firstWidth g i=s*m at first
  change outerWidth g i=s*n at outer
  change 0<s at sp
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ca : 0 < firstCubeGap g := sub_pos.mpr (mono (hg.2.2.1 2 (by decide : (0:I)<1)))
  have cb : firstCubeGap g < outerCubeGap g :=
    sub_lt_sub_right (mono (hg.2.2.1 2 (by decide : (1:I)<2))) _
  obtain ⟨_,Lp,LK,_,aL,aK⟩ := ratio_params ca cb
  change firstCubeGap g=h*L at aL
  change outerCubeGap g=h*K at aK
  change 0 < L at Lp
  change L < K at LK
  have Kp := Lp.trans LK
  obtain ⟨d,z,t,dp,zp,tp,endpt,unit,cz⟩ := reduced (hg.2.1 i 2) sp
  let x := z-t*n
  let y := z-t*(n-m)
  have aa : g i 0=d*x := by
    dsimp [x,outerWidth] at outer ⊢
    linear_combination endpt-outer-n*unit
  have bb : g i 1=d*y := by
    dsimp [y,x,firstWidth] at first aa ⊢
    linear_combination first+aa+m*unit
  have xp : 0 < x := pos_of_mul_pos_right (aa ▸ hg.2.1 i 0) dp.le
  have left : y=x+t*m := by dsimp [x,y]; ring
  have right : z=x+t*n := by dsimp [x]; ring
  have c : K*((g i 1)^3-(g i 0)^3)=L*((g i 2)^3-(g i 0)^3) := by
    have r := AxialSearch.rectangle hg i 2 1 0
    have q := AxialSearch.rectangle hg i 2 2 0
    dsimp [firstCubeGap,outerCubeGap] at aL aK
    linear_combination K*r-L*q+K*aL-L*aK
  have c' : K*(y^3-x^3)=L*(z^3-x^3) := by
    rw [aa,bb,endpt] at c
    apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne')
    linear_combination c
  have f := conjugate_factor xp tp mp mn Kp cz left right c'
  have e := (endpoint_divisor xp tp mp mn Kp cz left right c').2.1
  let G := coefficientContent K L m n
  let E := endpointFactor K L m n
  let S := x+y+z
  let N := z*n+x*(n-m)
  let v := N/(Int.gcd S N : ℤ)
  have gp : 0 < G := (reduced_endpoint tp cz left right c' e).1
  have ev : E=G*z*v := f.2.2.1
  have vp : 0 < v := f.2.2.2.2.1
  have qeq : reverseQuotient g i=z*v := by
    change E/G=z*v
    exact Int.ediv_eq_of_eq_mul_right gp.ne' (ev.trans (mul_assoc G z v))
  let T : Line g := ⟨i,d,![x,y,z],dp,by intro j; fin_cases j <;> first | exact aa | exact bb | exact endpt⟩
  refine ⟨T,rfl,zp,qeq ▸ ?_,?_⟩
  · exact mul_pos zp vp
  · change z^3 < 9*(E/G)^2
    exact f.2.2.2.2.2.2.2.2.2.2.2

/-- On either axis the exponent drops after removing the full coefficient
contents and using all three actual conjugate bounds. -/
theorem grid_conjugate_power {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    0 < axisQuotientProduct g ∧ (g 2 2)^3 < 729*(axisQuotientProduct g)^2 := by
  obtain ⟨T,tr,tp,tq,th⟩ := actual_line hg 2
  obtain ⟨P,pr,pp,pq,ph⟩ := actual_line hg 0
  obtain ⟨Q,qr,qp,qq,qh⟩ := actual_line hg 1
  have height := WholeSquareOneLineHeight.height_lt_three_line_product hg prim T P Q tr
    (by rw [tr,pr]; decide) (by rw [tr,qr]; decide)
  refine ⟨mul_pos (mul_pos pq qq) tq,?_⟩
  have h := three_line_power tp pp qp height th ph qh
  simpa only [axisQuotientProduct,mul_comm,mul_left_comm,mul_assoc] using h

/-- A linear cap for the quotient product on either axis gives an
absolute height cutoff. The axis may depend on the grid. -/
theorem conjugate_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {C : ℤ} (cap : axisQuotientProduct g≤C*g 2 2 ∨
      axisQuotientProduct (fun i j => g j i)≤C*g 2 2) : g 2 2 < 729*C^2 := by
  have bound {q : ℤ} (qp : 0 < q) (h : (g 2 2)^3 < 729*q^2) (hc : q≤C*g 2 2) :
      g 2 2 < 729*C^2 := by
    have sq := pow_le_pow_left₀ qp.le hc 2
    have f := h.trans_le (mul_le_mul_of_nonneg_left sq (by decide : (0:ℤ)≤729))
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (g 2 2))
    nlinarith only [f]
  rcases cap with h|h
  · obtain ⟨qp,pow⟩ := grid_conjugate_power hg prim
    exact bound qp pow h
  · have prim' : Primitive (fun i j => g j i) :=
      fun p hp all => prim p hp (fun i j => all j i)
    obtain ⟨qp,pow⟩ := grid_conjugate_power (AxialSearch.transpose_grid hg) prim'
    exact bound qp pow h

#print axioms grid_conjugate_power
#print axioms conjugate_cutoff

end OMA.SemiMagicCubes.WholeSquareReverseRowConjugate
