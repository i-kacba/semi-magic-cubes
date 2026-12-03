import WholeSquareFarArmSteps

/-! The leading coefficients of two horizontal chord equations and the far
vertical span distinguish the small lowest cell from the square-ratio case. -/
namespace OMA.SemiMagicCubes.WholeSquareFarArmSteps

theorem gap_error {x y Z M : ℤ} (xp : 0 < x) (xy : x < y) (yZ : y ≤ Z)
    (step : y-x ≤ M) (off : Z-y ≤ M) :
    0 ≤ 3*(y-x)*Z^2-(y^3-x^3) ∧
      3*(y-x)*Z^2-(y^3-x^3) ≤ 9*M^2*Z := by
  let h := y-x
  have hp : 0 < h := sub_pos.mpr xy
  have mp : 0 < M := hp.trans_le step
  have yp : 0 < y := xp.trans xy
  have zp : 0 < Z := yp.trans_le yZ
  change 0 ≤ 3*h*Z^2-(y^3-x^3) ∧ 3*h*Z^2-(y^3-x^3) ≤ _
  have low := (gap_bounds xp xy).2
  have ys : y^2 ≤ Z^2 := pow_le_pow_left₀ yp.le yZ 2
  have low' := mul_le_mul_of_nonneg_left ys (show 0 ≤ 3*h by omega)
  change y^3-x^3 ≤ 3*h*y^2 at low
  constructor
  · linarith only [low,low']
  · have off' : (Z-y)*(Z+y) ≤ M*(2*Z) := by
      exact mul_le_mul off (by omega) (by omega) mp.le
    have e1 : 3*h*((Z-y)*(Z+y)) ≤ 6*M^2*Z := calc
      _ ≤ 3*M*(M*(2*Z)) := mul_le_mul (by omega) off'
        (mul_nonneg (by omega) (by omega)) (by omega)
      _ = _ := by ring
    have e2 : 3*h^2*y ≤ 3*M^2*Z := by gcongr
    have e3 := pow_nonneg hp.le 3
    dsimp only [h] at e1 e2 e3 ⊢
    nlinarith only [e1,e2,e3]

theorem leading_error {a c r q d x u Z M : ℤ}
    (ap : 0 ≤ a) (cp : 0 ≤ c) (rp : 0 ≤ r) (qp : 0 ≤ q)
    (up : 0 ≤ u) (ux : u ≤ x) (xd : x ≤ d) (zp : 0 ≤ Z)
    (ha : a ≤ M) (hc : c ≤ M) (hr : r ≤ M) (hq : q ≤ M)
    (cap : d^3 ≤ M*Z^2)
    (horizontal : |a*d^2-c*x^2| ≤ 3*M^2*d)
    (vert_d : |d^3-3*q*Z^2| ≤ u^3+9*M^2*Z)
    (vert_x : |x^3-3*r*Z^2| ≤ u^3+9*M^2*Z) :
    9 * |a^3*q^2-c^3*r^2| * Z^4 ≤
      9*M^4*d^5+8*M^4*Z^2*(u^3+9*M^2*Z) := by
  have mp : 0 ≤ M := ap.trans ha
  have xp : 0 ≤ x := up.trans ux
  have dp : 0 ≤ d := xp.trans xd
  let A := a*d^2
  let B := c*x^2
  let F := u^3+9*M^2*Z
  have Ap : 0 ≤ A := by dsimp [A]; positivity
  have Bp : 0 ≤ B := by dsimp [B]; positivity
  have AM : A ≤ M*d^2 := by dsimp [A]; gcongr
  have BM : B ≤ M*d^2 := by dsimp [B]; gcongr
  have fac : A^2+A*B+B^2 ≤ 3*M^2*d^4 := by
    have t1 := pow_le_pow_left₀ Ap AM 2
    have t2 := mul_le_mul AM BM Bp (show 0 ≤ M*d^2 by positivity)
    have t3 := pow_le_pow_left₀ Bp BM 2
    nlinarith only [t1,t2,t3]
  have h1 : |a^3*d^6-c^3*x^6| ≤ 9*M^4*d^5 := calc
    _ = |(A-B)*(A^2+A*B+B^2)| := by
      congr 1
      dsimp [A,B]
      ring
    _ = |A-B| * (A^2+A*B+B^2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ A^2+A*B+B^2 by positivity)]
    _ ≤ (3*M^2*d)*(3*M^2*d^4) :=
      mul_le_mul horizontal fac (by positivity) (by positivity)
    _ = _ := by ring
  have axis {k z w : ℤ} (kp : 0 ≤ k) (kM : k ≤ M) (zpos : 0 ≤ z)
      (zcap : z^3 ≤ M*Z^2) (lp : 0 ≤ w) (lM : w ≤ M)
      (near : |z^3-3*k*Z^2| ≤ F) :
      |w^3*(z^6-9*k^2*Z^4)| ≤ 4*M^4*Z^2*F := by
    have h : 0 ≤ z^3+3*k*Z^2 := by positivity
    have kB := mul_le_mul_of_nonneg_right kM (show 0 ≤ 3*Z^2 by positivity)
    have sum : z^3+3*k*Z^2 ≤ 4*M*Z^2 := by nlinarith only [zcap,kB]
    calc
      _ = |w^3*((z^3-3*k*Z^2)*(z^3+3*k*Z^2))| := by
        congr 1
        ring
      _ = w^3*(|z^3-3*k*Z^2| * (z^3+3*k*Z^2)) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ w^3 by positivity),abs_of_nonneg h]
      _ ≤ M^3*(F*(4*M*Z^2)) :=
        mul_le_mul (pow_le_pow_left₀ lp lM 3)
          (mul_le_mul near sum h (by dsimp [F]; positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have h2 := axis qp hq dp cap ap ha vert_d
  have xcap := (pow_le_pow_left₀ xp xd 3).trans cap
  have h3 := axis rp hr xp xcap cp hc vert_x
  have triangle := (abs_add_le (a^3*d^6-c^3*x^6)
    (-(a^3*(d^6-9*q^2*Z^4))+c^3*(x^6-9*r^2*Z^4))).trans
      (add_le_add h1 ((abs_add_le _ _).trans (add_le_add (by simpa only [abs_neg] using h2) h3)))
  have eq : a^3*d^6-c^3*x^6+(-(a^3*(d^6-9*q^2*Z^4))+c^3*(x^6-9*r^2*Z^4)) =
      9*(a^3*q^2-c^3*r^2)*Z^4 := by ring
  rw [eq,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (9:ℤ) by decide),
    abs_of_nonneg (pow_nonneg zp 4)] at triangle
  dsimp [F] at triangle
  linarith only [triangle]

theorem lowest_not_small {a c r q d u Z M : ℤ}
    (mp : 1 ≤ M) (dlarge : 100*M^6 ≤ d) (zlarge : 100*M^6 ≤ Z)
    (cap : d^3 ≤ M*Z^2) (lead : a^3*q^2 ≠ c^3*r^2)
    (bound : 9 * |a^3*q^2-c^3*r^2| * Z^4 ≤
      9*M^4*d^5+8*M^4*Z^2*(u^3+9*M^2*Z)) :
    d^3 < (100*M^6)*u^3 := by
  let J := 100*M^6
  have mp' : 0 < M := by omega
  have Jp : 0 < J := by dsimp [J]; positivity
  have dp : 0 < d := Jp.trans_le dlarge
  have zp : 0 < Z := Jp.trans_le zlarge
  have zp4 : 0 < Z^4 := by positivity
  have mpos : 0 < M^6*Z^4 := by positivity
  have lead1 : 1 ≤ |a^3*q^2-c^3*r^2| := abs_pos.mpr (sub_ne_zero.mpr lead)
  have low : 9*J*Z^4 ≤
      J*(9*M^4*d^5+8*M^4*Z^2*(u^3+9*M^2*Z)) := by
    have lo := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lead1
      (show 0 ≤ (9:ℤ) by decide)) zp4.le
    nlinarith only [mul_le_mul_of_nonneg_left (lo.trans bound) Jp.le]
  by_contra! h
  change J*u^3 ≤ d^3 at h
  have dh := pow_le_pow_left₀ (pow_nonneg dp.le 3) cap 2
  have one : J*(9*M^4*d^5) ≤ 9*M^6*Z^4 := calc
    _ ≤ d*(9*M^4*d^5) := mul_le_mul_of_nonneg_right dlarge (by positivity)
    _ = (9*M^4)*(d^3)^2 := by ring
    _ ≤ (9*M^4)*(M*Z^2)^2 := mul_le_mul_of_nonneg_left dh (by positivity)
    _ = _ := by ring
  have uz := h.trans cap
  have zz : J*(9*M^2*Z) ≤ 9*M^2*Z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right zlarge (show 0 ≤ 9*M^2*Z by positivity)]
  have two : J*(8*M^4*Z^2*(u^3+9*M^2*Z)) ≤ 80*M^6*Z^4 := calc
    _ = (8*M^4*Z^2)*(J*u^3+J*(9*M^2*Z)) := by ring
    _ ≤ (8*M^4*Z^2)*(M*Z^2+9*M^2*Z^2) :=
      mul_le_mul_of_nonneg_left (add_le_add uz zz) (by positivity)
    _ ≤ (8*M^4*Z^2)*(M^2*Z^2+9*M^2*Z^2) := by
      have mm : M ≤ M^2 := by nlinarith only [mul_le_mul_of_nonneg_left mp mp'.le]
      gcongr
    _ = _ := by ring
  dsimp [J] at low one two
  nlinarith only [low,one,two,mpos]


theorem square_leading_height {a c r q d x M : ℤ}
    (ap : 0 < a) (ac : a < c) (rp : 0 < r) (qp : 0 < q)
    (da : a < d) (xc : c < x) (cM : c ≤ M) (rM : r ≤ M)
    (eq : a^3*q^2 = c^3*r^2)
    (horizontal : d^3-(d-a)^3 = x^3-(x-c)^3) :
    d ≤ M^7 := by
  let A := c*r*(2*d-a)
  let B := a*q*(2*x-c)
  have cp : 0 < c := ap.trans ac
  have mp : 0 < M := cp.trans_le cM
  have Ap : 0 < A := by dsimp [A]; exact mul_pos (mul_pos cp rp) (by omega)
  have Bp : 0 < B := by dsimp [B]; exact mul_pos (mul_pos ap qp) (by omega)
  have e : 3*a*(A^2-B^2) = (c^3-a^3)*(c*r)^2 := by
    dsimp [A,B]
    linear_combination 4*(c*r)^2*horizontal-3*(2*x-c)^2*eq
  have pos : 0 < (c^3-a^3)*(c*r)^2 := by
    have hc := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) ac
    exact mul_pos (sub_pos.mpr hc) (by positivity)
  have s : 0 < A^2-B^2 := pos_of_mul_pos_right (e.symm ▸ pos) (by positivity)
  have strict : B < A := by
    by_contra! h
    linarith only [pow_le_pow_left₀ Ap.le h 2,s]
  have low : A ≤ A^2-B^2 := calc
    _ ≤ A+B := by omega
    _ ≤ (A-B)*(A+B) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ A-B by omega) (by positivity : 0 ≤ A+B)
    _ = _ := by ring
  have dA : d ≤ A := calc
    _ ≤ 2*d-a := by omega
    _ ≤ c*r*(2*d-a) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ c*r by exact mul_pos cp rp) (by omega : 0 ≤ 2*d-a)
  have a3 : 1 ≤ 3*a := by omega
  have upper : (c^3-a^3)*(c*r)^2 ≤ M^7 := calc
    _ ≤ c^3*(c*r)^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [pow_pos ap 3]) (by positivity)
    _ ≤ M^3*(M*M)^2 := by gcongr
    _ = _ := by ring
  calc
    d ≤ A := dA
    _ ≤ A^2-B^2 := low
    _ ≤ 3*a*(A^2-B^2) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right a3 s.le
    _ = (c^3-a^3)*(c*r)^2 := e
    _ ≤ M^7 := upper


/-- With one incident arm, either the height is bounded directly or every
parallel increment across the two selected columns is bounded. -/
theorem one_incident_three_steps {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g)
    {i j l : Fin 3} (ik : i < 2) (jl : j < l) :
    let a := stepH g j l
    let C := 45*a*stepV g i 2
    let M := 12*a*C
    let L := 100*M^6
    height g ≤ max (L^2) (M^21) ∨ ∀ t : Fin 3, g t l-g t j ≤ 3*a*L := by
  dsimp only
  let a := stepH g j l
  let C := 45*a*stepV g i 2
  let M := 12*a*C
  let L := 100*M^6
  let Z := g 2 2
  let d := g 2 l
  let x := g 1 l
  let u := g 0 l
  let c := g 1 l-g 1 j
  let r := g 1 2-g 0 2
  let q := g 2 2-g 0 2
  change Z ≤ max (L^2) (M^21) ∨ ∀ t : Fin 3, g t l-g t j ≤ 3*a*L
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 2 jl)
  have Cp : 0 < C := by
    exact mul_pos (mul_pos (by decide) ap) (sub_pos.mpr (hg.2.2.2.1 2 ik))
  have CM : C ≤ M := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ 12*a by omega) Cp.le
  have mp : 0 < M := Cp.trans_le CM
  have m1 : 1 ≤ M := mp
  have Mp : M ≤ M^6 := by simpa using pow_le_pow_right₀ m1 (show 1 ≤ 6 by decide)
  have ml : M ≤ L := by
    dsimp [L]
    nlinarith only [Mp,pow_pos mp 6]
  have lp : 0 < L := mp.trans_le ml
  have Lsq : L ≤ L^2 := by nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ L by omega) lp.le]
  have big2 : 2*C ≤ L^2 := by
    have q : 2*M ≤ L := by dsimp [L]; nlinarith only [Mp,pow_pos mp 6]
    omega
  by_cases zsmall : Z ≤ max (L^2) (M^21)
  · exact Or.inl zsmall
  right
  have zl : L^2 < Z := (lt_of_not_ge zsmall).trans_le' (le_max_left _ _)
  have zz : 0 < Z := hg.2.1 2 2
  have zp : L ≤ Z := (Lsq.trans zl.le)
  have hd : d^3 ≤ C*Z^2 := one_incident hg ik jl (Or.inl rfl)
  have up : 0 < u := hg.2.1 0 l
  have ux : u < x := hg.2.2.2.1 l (by decide)
  have xd : x < d := hg.2.2.2.1 l (by decide)
  have dp : 0 < d := (up.trans ux).trans xd
  have dcap : d^3 ≤ M*Z^2 := hd.trans (mul_le_mul_of_nonneg_right CM (sq_nonneg Z))
  have dz : Z^2 < d^3 := (lower_corner hg ik jl).2.trans (lower_corner hg ik jl).1
  have dlarge : L ≤ d := by
    by_contra! h
    have h1 := pow_lt_pow_left₀ h dp.le (show 3 ≠ 0 by decide)
    have h2 := pow_lt_pow_left₀ zl (pow_nonneg lp.le 2) (show 2 ≠ 0 by decide)
    have h3 := pow_le_pow_right₀ (show 1 ≤ L by omega) (show 3 ≤ 4 by decide)
    nlinarith only [h1,h2,h3,dz]
  have zr : 2*C < Z := big2.trans_lt zl
  obtain ⟨ac,cM,_,_⟩ := (one_incident_middle hg ik jl).resolve_left (not_le_of_gt zr)
  have cp := ap.trans ac
  have aM := ac.le.trans cM
  have rp : 0 < r := sub_pos.mpr (hg.2.2.2.1 2 (show (0:Fin 3) < 1 by decide))
  have rq : r ≤ q := by
    have h := hg.2.2.2.1 2 (show (1:Fin 3) < 2 by decide)
    change g 1 2-g 0 2 ≤ g 2 2-g 0 2
    omega
  have qp := rp.trans_le rq
  have qC : q ≤ C := by
    apply le_of_mul_le_mul_right ?_ (pow_pos zz 2)
    have h := (gap_bounds (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3) < 2 by decide))).1
    change q*Z^2 < Z^3-g 0 2^3 at h
    linarith only [h,hd,AxialSearch.rectangle hg 0 2 l 2,pow_pos up 3]
  have qM := qC.trans CM
  have rM := rq.trans qM
  have hc : d^3-(d-a)^3 = x^3-(x-c)^3 := by
    have eq1 : d-a = g 2 j := by dsimp [d,a,stepH,farH]; ring
    have eq2 : x-c = g 1 j := by dsimp [x,c]; ring
    rw [eq1,eq2]
    linarith only [AxialSearch.rectangle hg 1 2 j l]
  have lead : a^3*q^2 ≠ c^3*r^2 := by
    intro he
    have da : a < d := by dsimp [a,d,stepH,farH]; have := hg.2.1 2 j; omega
    have xc : c < x := by dsimp [c,x]; have := hg.2.1 1 j; omega
    have small := square_leading_height ap ac rp qp da xc cM rM he hc
    have cub := pow_le_pow_left₀ dp.le small 3
    have big := (lt_of_not_ge zsmall).trans_le' (le_max_right _ _)
    have sq := pow_lt_pow_left₀ big (pow_nonneg mp.le 21) (show 2 ≠ 0 by decide)
    have ex := pow_le_pow_right₀ m1 (show 21 ≤ 42 by decide)
    nlinarith only [cub,sq,ex,dz]
  have nearH : |a*d^2-c*x^2| ≤ 3*M^2*d := by
    have e1 := gap_error (hg.2.1 2 j) (hg.2.2.1 2 jl) (le_refl d) aM
      (show d-d ≤ M by omega)
    have e2 := gap_error (hg.2.1 1 j) (hg.2.2.1 1 jl) (le_refl x) cM
      (show x-x ≤ M by omega)
    have e3 := mul_le_mul_of_nonneg_left xd.le (show 0 ≤ 9*M^2 by positivity)
    change 0 ≤ 3*a*d^2-(d^3-g 2 j^3) ∧ 3*a*d^2-(d^3-g 2 j^3) ≤ 9*M^2*d at e1
    change 0 ≤ 3*c*x^2-(x^3-g 1 j^3) ∧ 3*c*x^2-(x^3-g 1 j^3) ≤ 9*M^2*x at e2
    apply abs_le.mpr
    constructor <;> nlinarith only [e1.1,e1.2,e2.1,e2.2,e3,
      AxialSearch.rectangle hg 1 2 j l]
  have nearD : |d^3-3*q*Z^2| ≤ u^3+9*M^2*Z := by
    have err := gap_error (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3) < 2 by decide))
      (le_refl Z) qM (show Z-Z ≤ M by omega)
    change 0 ≤ 3*q*Z^2-(Z^3-g 0 2^3) ∧ 3*q*Z^2-(Z^3-g 0 2^3) ≤ 9*M^2*Z at err
    apply abs_le.mpr
    constructor <;> linarith only [err.1,err.2,AxialSearch.rectangle hg 0 2 l 2,pow_pos up 3]
  have nearX : |x^3-3*r*Z^2| ≤ u^3+9*M^2*Z := by
    have yZ := hg.2.2.2.1 2 (show (1:Fin 3) < 2 by decide)
    have off : Z-g 1 2 ≤ M := by
      have h := hg.2.2.2.1 2 (show (0:Fin 3) < 1 by decide)
      change g 2 2-g 1 2 ≤ M
      change g 2 2-g 0 2 ≤ M at qM
      omega
    have err := gap_error (hg.2.1 0 2) (hg.2.2.2.1 2 (show (0:Fin 3) < 1 by decide))
      yZ.le rM off
    change 0 ≤ 3*r*Z^2-(g 1 2^3-g 0 2^3) ∧
      3*r*Z^2-(g 1 2^3-g 0 2^3) ≤ 9*M^2*Z at err
    apply abs_le.mpr
    constructor <;> linarith only [err.1,err.2,AxialSearch.rectangle hg 0 1 l 2,pow_pos up 3]
  have ub := lowest_not_small m1 dlarge zp dcap lead
    (leading_error ap.le cp.le rp.le qp.le up.le ux.le xd.le zz.le
      aM cM rM qM dcap nearH nearD nearX)
  have ud : d^2 ≤ L*u^2 := by
    by_contra! h
    have e1 := mul_lt_mul_of_pos_right h dp
    have e2 := mul_le_mul_of_nonneg_left (ux.trans xd).le (show 0 ≤ L*u^2 by positivity)
    change d^3 < L*u^3 at ub
    nlinarith only [e1,e2,ub]
  intro t
  have tu : u ≤ g t l := (hg.2.2.2.1 l).monotone (by omega)
  have tp : 0 < g t l := up.trans_le tu
  have tstep := (gap_bounds (hg.2.1 t j) (hg.2.2.1 t jl)).1
  have far := (gap_bounds (hg.2.1 2 j) (hg.2.2.1 2 jl)).2
  change d^3-g 2 j^3 ≤ 3*a*d^2 at far
  apply le_of_mul_le_mul_right ?_ (pow_pos tp 2)
  have h1 := mul_le_mul_of_nonneg_left ud (show 0 ≤ 3*a by omega)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le tu 2)
    (show 0 ≤ 3*a*L by positivity)
  nlinarith only [tstep,far,h1,h2,AxialSearch.rectangle hg t 2 j l]


/-- The arithmetic input is a height cap for three bounded distinct
increments across one column pair. The superelliptic theorem in
increment_height.md supplies an effective cap. -/
theorem one_incident_height_of_parallel_cap
    (parallel_cap : ∀ K : ℤ, 0 < K → ∃ B : ℤ, ∀ g : ResearchClaims.Grid ℤ,
      ResearchClaims.SortedRootGrid g → ∀ j l : Fin 3, j < l →
        (∀ t, g t l-g t j ≤ K) → height g ≤ B)
    {a b : ℤ} (ap : 0 < a) (bp : 0 < b) :
    ∃ B : ℤ, ∀ g : ResearchClaims.Grid ℤ, ResearchClaims.SortedRootGrid g →
      ∀ i j l : Fin 3, i < 2 → j < l → stepH g j l = a → stepV g i 2 = b →
      height g ≤ B := by
  let C := 45*a*b
  let M := 12*a*C
  let L := 100*M^6
  obtain ⟨B,hB⟩ := parallel_cap (3*a*L) (by dsimp [L,M,C]; positivity)
  refine ⟨max (max (L^2) (M^21)) B, ?_⟩
  intro g hg i j l ik jl ha hb
  have h := one_incident_three_steps hg ik jl
  dsimp only at h
  rw [ha,hb] at h
  rcases h with low | steps
  · exact low.trans (le_max_left _ _)
  · exact (hB g hg j l jl steps).trans (le_max_right _ _)

#print axioms gap_error
#print axioms leading_error
#print axioms lowest_not_small
#print axioms square_leading_height
#print axioms one_incident_three_steps
#print axioms one_incident_height_of_parallel_cap
end OMA.SemiMagicCubes.WholeSquareFarArmSteps
