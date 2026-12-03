import WholeSquareOneLineGlobalHeight

/-! Effective primitive heights on three parallel lines from their ordinary
step fractions and the reduced ratio of their common cube gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseRowHeight
open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareSingleLineHeight

def endpointFactor (K L m n : ℤ) := (K-L)*n^3-K*(n-m)^3

/-- After removing the common content of a line, its largest root divides a
nonzero explicit integer in the two gap ratios. -/
theorem endpoint_divisor {x y z t m n K L : ℤ} (xp : 0 < x) (tp : 0 < t)
    (mp : 0 < m) (mn : m < n) (Kp : 0 < K) (co : IsCoprime z t)
    (left : y=x+t*m) (right : z=x+t*n) (ratio : K*(y^3-x^3)=L*(z^3-x^3)) :
    z ∣ endpointFactor K L m n ∧ 0 < endpointFactor K L m n ∧
      endpointFactor K L m n < (K-L)*n^3 := by
  let e := endpointFactor K L m n
  let l := n-m
  have lp : 0 < l := sub_pos.mpr mn
  have np := mp.trans mn
  have zp : 0 < z := by rw [right]; exact add_pos xp (mul_pos tp np)
  have ex : x=z-t*n := by linarith only [right]
  have ey : y=z-t*l := by dsimp [l]; linarith only [left,right]
  have f := ratio
  rw [ex,ey] at f
  have dv : z ∣ e*t^3 := by
    refine ⟨3*((K-L)*t*n*(t*n-z)-K*t*l*(t*l-z)),?_⟩
    dsimp [e,endpointFactor,l] at *
    linear_combination f
  have id : e*(z^3-x^3) = 3*K*z*t*n*l*m*(z*n+x*l) := by
    rw [ex]
    dsimp [e,endpointFactor,l] at *
    linear_combination n^3 * f
  have nonzero : 0 < e*(z^3-x^3) := by rw [id]; positivity
  have rise : x < z := by rw [right]; exact lt_add_of_pos_right x (mul_pos tp np)
  have ep := pos_of_mul_pos_left nonzero (sub_pos.mpr
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) rise)).le
  refine ⟨(co.pow_right (n:=3)).dvd_of_dvd_mul_right dv,ep,?_⟩
  unfold endpointFactor
  linarith only [mul_pos Kp (pow_pos (sub_pos.mpr mn) 3)]

def leading (K L m n : ℤ) := 3*(K*m-L*n)
def middle (K L m n : ℤ) := 3*((K-L)*n^2-K*(n-m)^2)

def coefficientContent (K L m n : ℤ) : ℤ :=
  Int.gcd (Int.gcd (leading K L m n) (middle K L m n) : ℤ) (endpointFactor K L m n)

/-- Removing the entire common factor of the three coefficients keeps both
rational-root divisibilities, including the full prime powers at 3. -/
theorem reduced_endpoint {x y z t m n K L : ℤ} (tp : 0 < t) (co : IsCoprime z t)
    (left : y=x+t*m) (right : z=x+t*n) (ratio : K*(y^3-x^3)=L*(z^3-x^3))
    (ep : 0 < endpointFactor K L m n) :
    let G := coefficientContent K L m n
    0 < G ∧ z*G ∣ endpointFactor K L m n ∧ t*G ∣ leading K L m n := by
  let G := coefficientContent K L m n
  let A := leading K L m n
  let B := middle K L m n
  let E := endpointFactor K L m n
  have gp : 0 < G := by
    dsimp [G,coefficientContent]
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr ep.ne')
  obtain ⟨a,ha⟩ : G ∣ A := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  obtain ⟨b,hb⟩ : G ∣ B := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
  obtain ⟨e,he⟩ : G ∣ E := Int.gcd_dvd_right _ _
  have f : A*z^2-B*z*t+E*t^2=0 := by
    apply mul_left_cancel₀ tp.ne'
    rw [mul_zero]
    rw [show x=z-t*n by linarith only [right],
      show y=z-t*(n-m) by linarith only [left,right]] at ratio
    dsimp [A,B,E,leading,middle,endpointFactor]
    linear_combination ratio
  rw [ha,hb,he] at f
  have f' : a*z^2-b*z*t+e*t^2=0 := by
    apply mul_left_cancel₀ gp.ne'
    linear_combination f
  have dz : z ∣ e*t^2 := ⟨b*t-a*z,by linear_combination f'⟩
  have dt : t ∣ a*z^2 := ⟨b*z-e*t,by linear_combination f'⟩
  obtain ⟨u,hu⟩ := (co.pow_right (n:=2)).dvd_of_dvd_mul_right dz
  obtain ⟨v,hv⟩ := (co.symm.pow_right (n:=2)).dvd_of_dvd_mul_right dt
  exact ⟨gp,⟨u,by change E=_; rw [he,hu]; ring⟩,
    ⟨v,by change A=_; rw [ha,hv]; ring⟩⟩

private theorem normalized_line {g : Grid ℤ} (hg : SortedRootGrid g) (i : I)
    {m n K L : ℤ} (mp : 0 < m) (mn : m < n) (co : IsCoprime m n) (Kp : 0 < K)
    (step : n*(g i 1-g i 0)=m*(g i 2-g i 0))
    (cube : K*(g i 1^3-g i 0^3)=L*(g i 2^3-g i 0^3)) :
    ∃ T : Line g,T.r=i ∧ 0 < T.a 2 ∧ T.a 2 ∣ endpointFactor K L m n ∧ T.a 2 < (K-L)*n^3 ∧
      0 < coefficientContent K L m n ∧
      T.a 2*coefficientContent K L m n ≤ endpointFactor K L m n := by
  let a := g i 0
  let b := g i 1
  let c := g i 2
  have np := mp.trans mn
  have wide : 0 < c-a := sub_pos.mpr (hg.2.2.1 i (by decide : (0:I) < 2))
  have dn : n ∣ c-a := co.symm.dvd_of_dvd_mul_left ⟨b-a,step.symm⟩
  obtain ⟨s,w⟩ := dn
  have sp := pos_of_mul_pos_right (w ▸ wide) np.le
  obtain ⟨d,z,t,dp,zp,tp,endpt,unit,cz⟩ := reduced (hg.2.1 i 2) sp
  let x := z-t*n
  let y := z-t*(n-m)
  have ae : a=d*x := by
    dsimp [x]; change c=d*z at endpt
    linear_combination endpt-w-n*unit
  have be : b=d*y := by
    have sub : b-a=s*m := by
      apply mul_left_cancel₀ np.ne'
      change n*(b-a)=m*(c-a) at step
      linear_combination step+m*w
    dsimp [y,x] at *
    linear_combination sub+ae+m*unit
  have ze : c=d*z := endpt
  have xpositive : 0 < x := pos_of_mul_pos_right (ae ▸ hg.2.1 i 0) dp.le
  have eq : K*(y^3-x^3)=L*(z^3-x^3) := by
    change K*(b^3-a^3)=L*(c^3-a^3) at cube
    rw [ae,be,ze] at cube
    apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne')
    linear_combination cube
  have bound := endpoint_divisor xpositive tp mp mn Kp cz
    (by dsimp [x,y];ring) (by dsimp [x];ring) eq
  let T : Line g := ⟨i,d,![x,y,z],dp,by intro j; fin_cases j <;> first | exact ae | exact be | exact ze⟩
  have red := reduced_endpoint tp cz (by dsimp [x,y];ring : y=x+t*m)
    (by dsimp [x];ring : z=x+t*n) eq bound.2.1
  exact ⟨T,rfl,zp,bound.1,(Int.le_of_dvd bound.2.1 bound.1).trans_lt bound.2.2,
    red.1,Int.le_of_dvd bound.2.1 red.2.1⟩

/-- A fixed-height cube-gap ratio and three small ordinary slopes on one
axis give an explicit height, with the three *actual* reduced denominators. -/
theorem grid_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {h K L : ℤ} (Lp : 0 < L) (LK : L < K) (cube : Horizontal g h L K)
    (m n : I → ℤ) (mp : ∀ i, 0 < m i) (mn : ∀ i, m i < n i)
    (co : ∀ i, IsCoprime (m i) (n i))
    (step : ∀ i, n i*(g i 1-g i 0)=m i*(g i 2-g i 0)) :
    g 2 2 < ((K-L)*(n 0*n 1*n 2))^3 := by
  have cubes (i : I) : K*(g i 1^3-g i 0^3)=L*(g i 2^3-g i 0^3) := by
    have a := AxialSearch.rectangle hg i 2 1 0
    have b := AxialSearch.rectangle hg i 2 2 0
    linear_combination K*a - L*b + K*cube.1 - L*cube.2
  have lines (i : I) := normalized_line (L:=L) hg i (mp i) (mn i) (co i) (Lp.trans LK) (step i) (cubes i)
  obtain ⟨T,r,tp,_,tu,_,_⟩ := lines 2
  obtain ⟨P,s,pp,_,pu,_,_⟩ := lines 0
  obtain ⟨Q,u,qp,_,qu,_,_⟩ := lines 1
  have z := WholeSquareOneLineHeight.height_lt_three_line_product hg prim T P Q r
    (by rw [r,s];decide) (by rw [r,u];decide)
  have prod := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right tu pp) qp
  have mid := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left pu (tp.trans tu)) qp
  have top := mul_lt_mul_of_pos_left qu (mul_pos (tp.trans tu) (pp.trans pu))
  calc
    _ < _ := z.trans (prod.trans (mid.trans top))
    _ = _ := by ring

/-- Each row contributes its complete coefficient content to the lower
side of the primitive grid height inequality. -/
theorem grid_content_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {h K L : ℤ} (Lp : 0 < L) (LK : L < K) (cube : Horizontal g h L K)
    (m n : I → ℤ) (mp : ∀ i, 0 < m i) (mn : ∀ i, m i < n i)
    (co : ∀ i, IsCoprime (m i) (n i))
    (step : ∀ i, n i*(g i 1-g i 0)=m i*(g i 2-g i 0)) :
    let G := fun i => coefficientContent K L (m i) (n i)
    let E := fun i => endpointFactor K L (m i) (n i)
    g 2 2*(G 0*G 1*G 2) < E 0*E 1*E 2 := by
  let G := fun i => coefficientContent K L (m i) (n i)
  let E := fun i => endpointFactor K L (m i) (n i)
  have lines (i : I) := normalized_line (L:=L) hg i (mp i) (mn i) (co i) (Lp.trans LK) (step i)
    (by have a := AxialSearch.rectangle hg i 2 1 0
        have b := AxialSearch.rectangle hg i 2 2 0
        linear_combination K*a - L*b + K*cube.1 - L*cube.2)
  obtain ⟨T,r,tp,_,_,gt,et⟩ := lines 2
  obtain ⟨P,s,pp,_,_,gp,ep⟩ := lines 0
  obtain ⟨Q,u,qp,_,_,gq,eq⟩ := lines 1
  have z := WholeSquareOneLineHeight.height_lt_three_line_product hg prim T P Q r
    (by rw [r,s];decide) (by rw [r,u];decide)
  have zp := mul_lt_mul_of_pos_right z (mul_pos (mul_pos gp gq) gt)
  have pq := mul_le_mul ep eq (mul_pos qp gq).le ((mul_pos pp gp).le.trans ep)
  have all := mul_le_mul pq et (mul_pos tp gt).le
    ((mul_pos (mul_pos pp gp) (mul_pos qp gq)).le.trans pq)
  calc
    _ < _ := zp
    _ = (P.a 2*G 0)*(Q.a 2*G 1)*(T.a 2*G 2) := by dsimp [G]; ring
    _ ≤ _ := all

#print axioms reduced_endpoint
#print axioms grid_content_height
#print axioms endpoint_divisor
#print axioms normalized_line
#print axioms grid_height
end OMA.SemiMagicCubes.WholeSquareReverseRowHeight
