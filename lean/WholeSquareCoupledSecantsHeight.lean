import WholeSquareCoupledSecants

/-! A curvature lower bound turns the two step tables into an absolute
height cap when three normalized secant determinants are bounded. -/
namespace OMA.SemiMagicCubes.WholeSquareCoupledSecants

open ResearchClaims PrimitiveRoots WholeSquareArchimedeanCap
open WholeSquareMixedDistortion

private theorem cube_sub_ge {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    (b-a)^3 ≤ b^3-a^3 := by
  have h := mul_nonneg (mul_nonneg ha (ha.trans ab)) (sub_nonneg.mpr ab)
  nlinarith only [h]

private def Q (a b : ℝ) : ℝ := a^2+a*b+b^2

/-- Quantitative convexity of the translated cube-root curve, using the
exact difference-of-cubes secants at its three nodes. -/
private theorem secant_lower {x y : Fin 3 → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (xp : ∀ i, 0<x i) (yp : ∀ i, 0<y i) {V : ℝ} (vp : 0<V)
    (level : ∀ i, y i^3=x i^3+V) :
    2*(x 1-x 0)*(x 2-x 1)*(y 0)^2*V*(x 2-x 0)^3 ≤
      9*((x 1-x 0)*(y 2-y 1)-(x 2-x 1)*(y 1-y 0))*(y 2)^8 := by
  let r (i : Fin 3) := x i/y i
  have rr (i : Fin 3) : r i*y i=x i := div_mul_cancel₀ _ (yp i).ne'
  have rp (i : Fin 3) : 0<r i := div_pos (xp i) (yp i)
  have rb (i : Fin 3) : r i≤1 := by
    apply (div_le_one (yp i)).mpr
    apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).le_iff_le.mp
    linarith only [level i,vp]
  have powers (i : Fin 3) : r i^3*y i^3=x i^3 := by rw [← mul_pow,rr]
  have diff (i j : Fin 3) :
      (r j^3-r i^3)*(y i^3*y j^3)=V*(x j^3-x i^3) := by
    calc
      _ = (r j^3*y j^3)*y i^3-(r i^3*y i^3)*y j^3 := by ring
      _ = _ := by rw [powers,powers,level i,level j]; ring
  have rmono : StrictMono r := by
    intro i j ij
    have cmp : 0 < x j^3-x i^3 := sub_pos.mpr
      (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3) (hx ij))
    have h := mul_pos vp cmp
    rw [← diff] at h
    exact (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).lt_iff_lt.mp
      (sub_pos.mp (pos_of_mul_pos_left h (mul_nonneg (pow_nonneg (yp i).le 3)
        (pow_nonneg (yp j).le 3))))
  let a := r 0
  let b := r 1
  let c := r 2
  let Z := y 2
  let p := x 1-x 0
  let q := x 2-x 1
  have pp : 0<p := sub_pos.mpr (hx (by decide))
  have qp : 0<q := sub_pos.mpr (hx (by decide))
  have ypZ : 0<Z := yp 2
  have ap : 0<a := rp 0
  have bp : 0<b := rp 1
  have cp : 0<c := rp 2
  have ab : a≤b := (rmono (by decide : (0:Fin 3)<1)).le
  have bc : b≤c := (rmono (by decide : (1:Fin 3)<2)).le
  have ac := ab.trans bc
  have yb (i : Fin 3) : y i≤Z := hy.monotone (by omega)
  let t (i j : Fin 3) := Q (x i) (x j)/Q (y i) (y j)
  have Qp (i j : Fin 3) : 0<Q (y i) (y j) := by
    unfold Q
    nlinarith only [sq_pos_of_pos (yp i),mul_pos (yp i) (yp j),sq_nonneg (y j)]
  have tb (i j) : t i j*Q (y i) (y j)=Q (x i) (x j) := div_mul_cancel₀ _ (Qp i j).ne'
  have upper (i j : Fin 3) : Q (y i) (y j) ≤ 3*Z^2 := by
    unfold Q
    nlinarith only [pow_le_pow_left₀ (yp i).le (yb i) 2,
      pow_le_pow_left₀ (yp j).le (yb j) 2,
      mul_le_mul (yb i) (yb j) (yp j).le ypZ.le]
  have eq1 : (b^2-t 0 1)*Q (y 0) (y 1) =
      (y 0)^2*(b^2-a^2)+y 0*y 1*(b*(b-a)) := by
    rw [sub_mul,tb]
    rw [← rr 0,← rr 1]
    change b^2*Q (y 0) (y 1)-Q (a*y 0) (b*y 1)=_
    unfold Q
    ring
  have eq2 : (t 1 2-b^2)*Q (y 1) (y 2) =
      (y 2)^2*(c^2-b^2)+y 1*y 2*(b*(c-b)) := by
    rw [sub_mul,tb]
    rw [← rr 1,← rr 2]
    change Q (b*y 1) (c*y 2)-b^2*Q (y 1) (y 2)=_
    unfold Q
    ring
  have lb1 : (y 0)^2*(b^2-a^2) ≤ (b^2-t 0 1)*Q (y 0) (y 1) := by
    rw [eq1]
    have h := mul_nonneg (mul_nonneg (yp 0).le (yp 1).le)
      (mul_nonneg bp.le (sub_nonneg.mpr ab))
    linarith only [h]
  have lb2 : (y 0)^2*(c^2-b^2) ≤ (t 1 2-b^2)*Q (y 1) (y 2) := by
    rw [eq2]
    have h := mul_nonneg (mul_nonneg (yp 1).le (yp 2).le)
      (mul_nonneg bp.le (sub_nonneg.mpr bc))
    have cross := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (yp 0).le (yb 0) 2)
      (sub_nonneg.mpr (pow_le_pow_left₀ bp.le bc 2))
    nlinarith only [h,cross]
  have sa := nonneg_of_mul_nonneg_left
    ((mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ ap.le ab 2))).trans lb1)
    (Qp 0 1)
  have sb := nonneg_of_mul_nonneg_left
    ((mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ bp.le bc 2))).trans lb2)
    (Qp 1 2)
  have quad : (y 0)^2*(c^2-a^2) ≤ (t 1 2-t 0 1)*(3*Z^2) := by
    have ha := lb1.trans (mul_le_mul_of_nonneg_left (upper 0 1) sa)
    have hb := lb2.trans (mul_le_mul_of_nonneg_left (upper 1 2) sb)
    nlinarith only [ha,hb]
  have rho : 0≤c^3-a^3 := sub_nonneg.mpr ((Odd.strictMono_pow (R := ℝ)
    (by decide : Odd 3)).monotone ac)
  have powdiff : 2*(c^3-a^3) ≤ 3*(c^2-a^2) := by
    have cb : c≤1 := rb 2
    have aa : a^2≤a := by nlinarith only [mul_le_mul_of_nonneg_right (rb 0) ap.le]
    have cc : c^2≤c := by nlinarith only [mul_le_mul_of_nonneg_right cb cp.le]
    have m1 : c*a≤a := by nlinarith only [mul_le_mul_of_nonneg_right cb ap.le]
    have m2 : c*a≤c := by nlinarith only [mul_le_mul_of_nonneg_left (rb 0) cp.le]
    have high : 2*(c^2+c*a+a^2) ≤ 3*(c+a) := by linarith only [aa,cc,m1,m2]
    nlinarith only [mul_le_mul_of_nonneg_right high (sub_nonneg.mpr ac)]
  have low : 2*V*(x 2-x 0)^3 ≤ 3*(c^2-a^2)*Z^6 := calc
    _ ≤ 2*V*(x 2^3-x 0^3) :=
      mul_le_mul_of_nonneg_left (cube_sub_ge (xp 0).le (hx.monotone (by decide))) (by positivity)
    _ = 2*(c^3-a^3)*(y 0^3*y 2^3) := by
      change 2*V*(x 2^3-x 0^3)=2*(r 2^3-r 0^3)*(y 0^3*y 2^3)
      linear_combination -2*diff 0 2
    _ ≤ (2*(c^3-a^3))*(Z^3*Z^3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (yp 0).le (yb 0) 3) (by positivity))
        (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right powdiff (pow_nonneg ypZ.le 6)]
  have exact_slope {i j : Fin 3} (ij : i<j) : (x j-x i)*t i j=y j-y i := by
    have e : (x j-x i)*Q (x i) (x j)=(y j-y i)*Q (y i) (y j) := by
      unfold Q
      linear_combination level i-level j
    apply mul_right_cancel₀ (Qp i j).ne'
    rw [mul_assoc,tb]
    exact e
  have area : p*q*(t 1 2-t 0 1)=p*(y 2-y 1)-q*(y 1-y 0) := by
    rw [show p*q*(t 1 2-t 0 1)=p*(q*t 1 2)-q*(p*t 0 1) by ring]
    rw [show q*t 1 2=y 2-y 1 from exact_slope (by decide),
      show p*t 0 1=y 1-y 0 from exact_slope (by decide)]
  have a1 := mul_le_mul_of_nonneg_left low (sq_nonneg (y 0))
  have a2 := mul_le_mul_of_nonneg_right quad (show 0≤3*Z^6 by positivity)
  have plain : 2*(y 0)^2*V*(x 2-x 0)^3 ≤ 9*(t 1 2-t 0 1)*Z^8 := by
    nlinarith only [a1,a2]
  have times := mul_le_mul_of_nonneg_left plain (mul_pos pp qp).le
  change 2*p*q*(y 0)^2*V*(x 2-x 0)^3 ≤ 9*(p*(y 2-y 1)-q*(y 1-y 0))*Z^8
  rw [← area]
  nlinarith only [times]

theorem outer_curvature {g : Grid ℤ} (hg : SortedRootGrid g) :
    (hor g)^4*(ver g)^5 ≤ 9*rowArea g 0 2*(g 2 2)^8 := by
  let x (i : Fin 3) := (g 0 i : ℝ)
  let y (i : Fin 3) := (g 2 i : ℝ)
  let V := (g 2 0 : ℝ)^3-(g 0 0 : ℝ)^3
  let W : ℝ := hor g
  let T : ℝ := ver g
  have hy : StrictMono y := fun _ _ h => by dsimp [y]; exact_mod_cast hg.2.2.1 2 h
  have hx : StrictMono x := fun _ _ h => by dsimp [x]; exact_mod_cast hg.2.2.1 0 h
  have xp (i : Fin 3) : 0<x i := by dsimp [x]; exact_mod_cast hg.2.1 0 i
  have yp (i : Fin 3) : 0<y i := by dsimp [y]; exact_mod_cast hg.2.1 2 i
  have ht : 0<T := by
    dsimp [T,ver]
    exact_mod_cast (sub_pos.mpr (hg.2.2.2.1 0 (by decide : (0:Fin 3)<2)))
  have t : T=y 0-x 0 := by simp [T,ver,x,y]
  have w : W=x 2-x 0 := by simp [W,hor,x]
  have vp : T^3≤V := by
    rw [t]
    apply cube_sub_ge (xp 0).le
    linarith only [t,ht]
  have vpp := (pow_pos ht 3).trans_le vp
  have level (i : Fin 3) : y i^3=x i^3+V := by
    have r := AxialSearch.rectangle hg 0 2 0 i
    have cast : (g 0 0 : ℝ)^3+(g 2 i : ℝ)^3=(g 0 i : ℝ)^3+(g 2 0 : ℝ)^3 := by
      exact_mod_cast (show g 0 0^3+g 2 i^3=g 0 i^3+g 2 0^3 by linarith only [r])
    dsimp [x,y,V]
    linarith only [cast]
  have h := secant_lower hx hy xp yp vpp level
  have p : 1≤x 1-x 0 := by
    have e := hg.2.2.1 0 (by decide : (0:Fin 3)<1)
    dsimp [x]
    exact_mod_cast (show (1:ℤ)≤g 0 1-g 0 0 by omega)
  have q : 1≤x 2-x 1 := by
    have e := hg.2.2.1 0 (by decide : (1:Fin 3)<2)
    dsimp [x]
    exact_mod_cast (show (1:ℤ)≤g 0 2-g 0 1 by omega)
  have wp : 0<W := w ▸ sub_pos.mpr (hx (by decide))
  have pq : W≤2*(x 1-x 0)*(x 2-x 1) := by
    rw [w]
    nlinarith only [mul_le_mul_of_nonneg_left q (show 0≤x 1-x 0 by linarith only [p]),
      mul_le_mul_of_nonneg_right p (show 0≤x 2-x 1 by linarith only [q])]
  have yy : T^2≤(y 0)^2 := pow_le_pow_left₀ ht.le (by linarith only [t,xp 0]) 2
  have all : W^4*T^5 ≤
      9*((x 1-x 0)*(y 2-y 1)-(x 2-x 1)*(y 1-y 0))*(y 2)^8 := calc
    _ = (W*(T^2*T^3))*W^3 := by ring
    _ ≤ ((2*(x 1-x 0)*(x 2-x 1))*((y 0)^2*V))*W^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul pq (mul_le_mul yy vp (by positivity) (sq_nonneg _))
        (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by rw [w]; nlinarith only [h]
  have raw : (hor g : ℝ)^4*(ver g : ℝ)^5 ≤
      9*(rowArea g 0 2 : ℝ)*(g 2 2 : ℝ)^8 := by
    simpa only [W,T,x,y,rowArea,WholeSquareSecantArea.area,Int.cast_sub,Int.cast_mul] using all
  exact_mod_cast raw

private theorem height_from_spans {g : Grid ℤ} (hg : SortedRootGrid g)
    {F : ℤ} (fp : 0<F) (wideh : g 2 2<F*hor g) (widev : g 2 2<F*ver g) :
    g 2 2 < 9*F^9*rowArea g 0 2 := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 2 2
  have H := pow_lt_pow_left₀ wideh zp.le (show 4≠0 by decide)
  have T := pow_lt_pow_left₀ widev zp.le (show 5≠0 by decide)
  have hp : 0<hor g := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have step : Z^9 < F^9*((hor g)^4*(ver g)^5) := calc
    _ = Z^4*Z^5 := by ring
    _ < (F*hor g)^4*Z^5 := mul_lt_mul_of_pos_right H (pow_pos zp 5)
    _ ≤ (F*hor g)^4*(F*ver g)^5 := mul_le_mul_of_nonneg_left T.le (by positivity)
    _ = _ := by ring
  have j := step.trans_le (mul_le_mul_of_nonneg_left (outer_curvature hg) (pow_nonneg fp.le 9))
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 8)).mp
  nlinarith only [j]

/-- It suffices to bound the first adjacent secant in both normalized step
tables and one outer secant. This gives a uniform absolute height bound
with no assumptions about relative spread or size of the first root. -/
theorem height_of_three_secants {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d e L : ℤ} (hd : 0<d) (he : 0<e) {u v x y : Fin 3 → ℤ}
    (row : Steps g d u v) (col : Steps (fun r s => g s r) e x y)
    (hrow : cross u v 0 1≤L) (hcol : cross x y 0 1≤L) (hout : cross u v 0 2≤L) :
    g 2 2 < 4608*L^20 := by
  let Z := g 2 2
  let S := outside g
  let K := mixedDet g
  let A := cross u v 0 1
  let B := cross x y 0 1
  let C := cross u v 0 2
  let P := (d*e)^2
  have zp : 0<Z := hg.2.1 2 2
  have pp : 0<P := by dsimp [P]; positivity
  obtain ⟨kd,ea,db⟩ := opposite_scale hg prim hd he row col
  change P≤K at kd
  have ap : 0<A := (pow_pos he 2).trans ea
  have bp : 0<B := (pow_pos hd 2).trans db
  have lp : 0<L := ap.trans_le hrow
  have spanS : S<hor g ∧ S<ver g := by
    unfold S outside hor ver
    constructor
    · linarith only [hg.2.2.1 2 (show (0:Fin 3)<2 by decide)]
    · linarith only [hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have sp : 0<S := pos_of_mul_pos_left
    ((mul_pos (pp.trans_le kd) (sub_pos.mpr (hg.2.2.1 0 (by decide : (0:Fin 3)<2)))).trans
      (row_transfer hg).2) ((mixed_det_positive hg).trans (row_transfer hg).1).le
  have rel := relative_width hg
  rw [area_step_scale row,colArea,area_step_scale col] at rel
  change Z*K^2 < 2*S*((d^2*A)*(e^2*B)) at rel
  have floor : P≤K^2 := calc
    _ ≤ P^2 := by nlinarith only [mul_nonneg pp.le (show 0≤P-1 by omega)]
    _ ≤ K^2 := pow_le_pow_left₀ pp.le kd 2
  have raw : P*Z < P*(2*L^2*S) := calc
    _ ≤ Z*K^2 := by nlinarith only [mul_le_mul_of_nonneg_right floor zp.le]
    _ < 2*S*((d^2*A)*(e^2*B)) := rel
    _ = (2*S*P)*(A*B) := by dsimp [P]; ring
    _ ≤ (2*S*P)*(L*L) := mul_le_mul_of_nonneg_left
      (mul_le_mul hrow hcol bp.le lp.le) (by positivity)
    _ = _ := by ring
  have zsmall : Z<2*L^2*S := (mul_lt_mul_iff_right₀ pp).mp raw
  have wideh : Z < (2*L^2)*hor g := zsmall.trans (mul_lt_mul_of_pos_left spanS.1 (by positivity))
  have widev : Z < (2*L^2)*ver g := zsmall.trans (mul_lt_mul_of_pos_left spanS.2 (by positivity))
  have cp : 0<C := cross_pos hg row (by decide)
  have ca : rowArea g 0 2≤L^2 := by
    rw [area_step_scale row]
    exact (mul_le_mul (db.le.trans hcol) hout cp.le lp.le).trans_eq (by ring)
  calc
    Z < 9*(2*L^2)^9*rowArea g 0 2 := height_from_spans hg (by positivity) wideh widev
    _ ≤ 9*(2*L^2)^9*L^2 := mul_le_mul_of_nonneg_left ca (by positivity)
    _ = _ := by ring

private theorem last_cross_lt_outer {g : Grid ℤ} (hg : SortedRootGrid g)
    {d : ℤ} (hd : 0<d) {u v : Fin 3 → ℤ} (row : Steps g d u v) :
    cross u v 1 2 < cross u v 0 2 := by
  have s : rowArea g 1 2 < rowArea g 0 2 := by
    linarith only [row_area_sum g,(row_transfer hg).1]
  rw [area_step_scale row 1 2,area_step_scale row 0 2] at s
  exact (mul_lt_mul_iff_right₀ (pow_pos hd 2)).mp s

private theorem scale_from_outer {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d L : ℤ} (hd : 0<d) {u v : Fin 3 → ℤ} (row : Steps g d u v)
    (hout : cross u v 0 2≤L) : d≤L^2 := by
  have h := scale_dvd_product hg prim hd.ne' row
    (i:=2) (j:=0) (k:=1) (by intro r; fin_cases r <;> decide)
  have eh : cross u v 2 0*cross u v 2 1=cross u v 0 2*cross u v 1 2 := by
    unfold cross
    ring
  rw [eh] at h
  have a := cross_pos hg row (by decide : (0:Fin 3)<2)
  have b := cross_pos hg row (by decide : (1:Fin 3)<2)
  exact (Int.le_of_dvd (mul_pos a b) h).trans
    ((mul_le_mul hout ((last_cross_lt_outer hg hd row).le.trans hout)
      b.le (a.trans_le hout).le).trans_eq (by ring))

private theorem first_area_cap {g : Grid ℤ} (hg : SortedRootGrid g)
    {d L : ℤ} (hd : 0<d) {u v : Fin 3 → ℤ} (row : Steps g d u v)
    (kd : d^2 ≤ mixedDet g) (hout : cross u v 0 2≤L) :
    rowArea g 0 1 ≤ (L+1)*mixedDet g := by
  have a := cross_pos hg row (by decide : (0:Fin 3)<2)
  have b := cross_pos hg row (by decide : (1:Fin 3)<2)
  have outer : rowArea g 0 2 ≤ mixedDet g*L := by
    rw [area_step_scale row]
    exact mul_le_mul kd hout a.le (mixed_det_positive hg).le
  have bp : 0<rowArea g 1 2 := by
    rw [area_step_scale row]
    exact mul_pos (pow_pos hd 2) b
  nlinarith only [row_area_sum g,outer,bp]

/-- Two bounded outer normalized secants suffice. The last adjacent
secant is smaller than the outer one on each axis, so the two secants
through the last row bound the scale by primitivity. -/
theorem height_of_two_outer_secants {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d e L : ℤ} (hd : 0<d) (he : 0<e) {u v x y : Fin 3 → ℤ}
    (row : Steps g d u v) (col : Steps (fun r s => g s r) e x y)
    (hout : cross u v 0 2≤L) (vout : cross x y 0 2≤L) :
    g 2 2 < 4608*(L+1)^18*L^5 := by
  let Z := g 2 2
  let S := outside g
  let K := mixedDet g
  let F := 2*(L+1)^2
  have ht := AxialSearch.transpose_grid hg
  have kp : 0<K := mixed_det_positive hg
  have cp := cross_pos hg row (by decide : (0:Fin 3)<2)
  have lp : 0<L := cp.trans_le hout
  have fp : 0<F := by dsimp [F]; positivity
  have kd := (opposite_scale hg prim hd he row col).1
  have hdd : d^2≤K := (pow_le_pow_left₀ hd.le
    (by nlinarith only [mul_nonneg hd.le (show 0≤e-1 by omega)] : d≤d*e) 2).trans kd
  have hee : e^2≤K := (pow_le_pow_left₀ he.le
    (by nlinarith only [mul_nonneg he.le (show 0≤d-1 by omega)] : e≤d*e) 2).trans kd
  have a := first_area_cap hg hd row hdd hout
  have b : colArea g 0 1≤(L+1)*K := by
    have h : e^2 ≤ mixedDet (fun r s => g s r) := by simpa only [mixedDet_transpose] using hee
    simpa only [mixedDet_transpose,colArea,K] using first_area_cap ht he col h vout
  have ap : 0<rowArea g 0 1 := kp.trans (row_transfer hg).1
  have bp : 0<colArea g 0 1 := kp.trans (col_transfer hg).1
  have sp : 0<S := pos_of_mul_pos_left
    ((mul_pos kp (sub_pos.mpr (hg.2.2.1 0 (by decide : (0:Fin 3)<2)))).trans
      (row_transfer hg).2) ap.le
  have bounds := mul_le_mul a b bp.le (show 0≤(L+1)*K by positivity)
  have rel := relative_width hg
  have relative : Z<F*S := by
    apply (mul_lt_mul_iff_left₀ (pow_pos kp 2)).mp
    have step := mul_le_mul_of_nonneg_left bounds (show 0≤2*S by positivity)
    change Z*K^2 < 2*S*(rowArea g 0 1*colArea g 0 1) at rel
    dsimp [F]
    nlinarith only [step,rel]
  have sh : S<hor g := by
    unfold S outside hor
    linarith only [hg.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have sv : S<ver g := by
    unfold S outside ver
    linarith only [hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have dh := scale_from_outer hg prim hd row hout
  have cap : rowArea g 0 2≤L^5 := by
    rw [area_step_scale row]
    exact (mul_le_mul (pow_le_pow_left₀ hd.le dh 2) hout cp.le (by positivity)).trans_eq (by ring)
  calc
    Z < 9*F^9*rowArea g 0 2 := height_from_spans hg fp
      (relative.trans (mul_lt_mul_of_pos_left sh fp)) (relative.trans (mul_lt_mul_of_pos_left sv fp))
    _ ≤ 9*F^9*L^5 := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by dsimp [F]; ring

theorem two_normalized_span_caps {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d e L : ℤ} (hd : 0<d) (he : 0<e) {u v x y : Fin 3 → ℤ}
    (row : Steps g d u v) (col : Steps (fun r s => g s r) e x y)
    (hout : cross u v 0 2≤L) (vout : cross x y 0 2≤L) :
    max (u 0+v 0) (x 0+y 0) < 4608*(L+1)^18*L^5 := by
  have h := height_of_two_outer_secants hg prim hd he row col hout vout
  have step {a Q W : ℤ} (ha : 0<a) (hw : 0<W) (eq : W=a*Q) : Q≤W := by
    have qp : 0<Q := pos_of_mul_pos_right (eq ▸ hw) ha.le
    nlinarith only [eq,mul_nonneg (show 0≤a-1 by omega) qp.le]
  have H : hor g=d*(u 0+v 0) := by
    unfold hor
    linarith only [(row 0).1,(row 0).2]
  have V : ver g=e*(x 0+y 0) := by
    unfold ver
    have ex : g 1 0=g 0 0+e*x 0 := (col 0).1
    have ey : g 2 0=g 1 0+e*y 0 := (col 0).2
    linarith only [ex,ey]
  have hp : 0<hor g := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have vp : 0<ver g := sub_pos.mpr (hg.2.2.2.1 0 (by decide))
  have hZ : hor g<g 2 2 := by
    unfold hor
    linarith only [hg.2.1 0 0,hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  have vZ : ver g<g 2 2 := by
    unfold ver
    linarith only [hg.2.1 0 0,hg.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  exact max_lt (lt_of_le_of_lt (step hd hp H) (hZ.trans h))
    (lt_of_le_of_lt (step he vp V) (vZ.trans h))

#print axioms outer_curvature
#print axioms height_of_three_secants
#print axioms height_of_two_outer_secants
#print axioms two_normalized_span_caps

end OMA.SemiMagicCubes.WholeSquareCoupledSecants
