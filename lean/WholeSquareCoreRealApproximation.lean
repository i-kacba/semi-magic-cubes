import WholeSquareFixedCoreFibre

/-! Real approximation at the marked points of the reciprocal-content fibre. -/
namespace OMA.SemiMagicCubes.WholeSquareCoreRealApproximation

open ResearchClaims
open WholeSquareFixedCoreFibre (poleDen colValue)

abbrev I := Fin 3

/-- At the zero belonging to the third row, all column readings are
ratios from that row. -/
theorem lower_mark_values {M : Grid ℚ} {a b : ℚ} (bn : b ≠ 0)
    (row : ∀ j, M 2 j = a*M 0 j+b*M 1 j) (m20 : M 2 0 ≠ 0) (j : I) :
    colValue M (-a/b) j = M 2 j/M 2 0 := by
  have e (j : I) : M 0 j*(-a/b)-M 1 j = -M 2 j/b := by
    apply (eq_div_iff bn).mpr
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ bn]
    linear_combination row j
  rw [colValue,poleDen,e j,e 0]
  field_simp [bn,m20]

/-- At any of the three column marks, both row readings are ratios
of entries of its column. -/
theorem column_mark_values {M : Grid ℚ} {a b : ℚ}
    (row : ∀ j, M 2 j = a*M 0 j+b*M 1 j) {j : I} (mn : M 0 j ≠ 0) :
    a+b*(M 1 j/M 0 j) = M 2 j/M 0 j := by
  apply (eq_div_iff mn).mpr
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ mn]
  exact (row j).symm

/-- The normalized perturbation at the lower mark uses only one of
the crossed minors, after the factor from the mark itself cancels. -/
theorem lower_mark_error {M : Grid ℚ} {a b t : ℚ} {j : I}
    (row : ∀ j, M 2 j = a*M 0 j+b*M 1 j) (d : poleDen M t ≠ 0) (rn : M 2 j ≠ 0)
    (bp : b ≠ 0) :
    colValue M t j/(M 2 j/M 2 0)-1 =
      (M 0 j*M 2 0-M 0 0*M 2 j)*(t-(-a/b))/(poleDen M t*M 2 j) := by
  apply (eq_div_iff (mul_ne_zero d rn)).mpr
  calc
    _ = (M 0 j*t-M 1 j)*M 2 0-poleDen M t*M 2 j := by
      unfold colValue
      field_simp [d,rn,mul_ne_zero d rn]
    _ = _ := by
      unfold poleDen
      rw [row 0,row j]
      field_simp [bp]
      ring

/-- A nonzero rational branch separation has integer numerator after
clearing both known positive denominators. -/
theorem integer_mark_separation {a b c d : ℤ} (bp : 0 < b) (dp : 0 < d)
    (ordered : (a:ℚ)/b < (c:ℚ)/d) :
    1 ≤ ((b:ℚ)*d)*((c:ℚ)/d-(a:ℚ)/b) := by
  have bq : 0 < (b:ℚ) := by exact_mod_cast bp
  have dq : 0 < (d:ℚ) := by exact_mod_cast dp
  have e : ((b:ℚ)*d)*((c:ℚ)/d-(a:ℚ)/b) = ((b*c-d*a:ℤ):ℚ) := by
    field_simp [bq.ne',dq.ne']
    push_cast
    ring
  have pos : 0 < ((b*c-d*a:ℤ):ℚ) := e ▸ mul_pos (mul_pos bq dq) (sub_pos.mpr ordered)
  have p : 0 < b*c-d*a := by exact_mod_cast pos
  rw [e]
  exact_mod_cast (show 1 ≤ b*c-d*a by omega)

private theorem cubic_error_le (x : ℚ) (xp : 0 < x) :
    (x-1)^2*(x+2) ≤ 2*(x^3-1)^2 := by
  have e₁ : x+2 ≤ 2*(x+1)^2 := by nlinarith only [sq_nonneg x,xp]
  have e₂ : (x+1)^2 ≤ (x^2+x+1)^2 :=
    pow_le_pow_left₀ (by linarith) (by nlinarith only [sq_nonneg x]) 2
  calc
    _ ≤ (x-1)^2*(2*(x^2+x+1)^2) :=
      mul_le_mul_of_nonneg_left (e₁.trans (mul_le_mul_of_nonneg_left e₂ (by norm_num))) (sq_nonneg _)
    _ = _ := by ring

def tangentError (r x y : ℚ) := y-1-r*(x-1)

/-- On the positive branch the tangent at (1,1) has no second positive
intersection when the normalized cubic coefficient exceeds one. -/
theorem tangent_ne {r x y : ℚ} (hr : 1 < r) (yp : 0 < y) (nx : x ≠ 1)
    (curve : y^3-1 = r*(x^3-1)) : tangentError r x y ≠ 0 := by
  intro h
  have yeq : y = 1+r*(x-1) := by unfold tangentError at h; linarith
  have e : (x-1)^2*(r*(r-1)*((r+1)*(x-1)+3)) = 0 := by
    rw [yeq] at curve
    linear_combination curve
  have d : (r+1)*(x-1)+3 = 0 := by
    have zn : (x-1)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr nx)
    have rrp : r*(r-1) ≠ 0 := (mul_pos (by linarith) (sub_pos.mpr hr)).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left zn)).resolve_left rrp
  have e' : (r+1)*y = 1-2*r := by linear_combination (r+1)*yeq+r*d
  have pp := mul_pos (show 0 < r+1 by linarith) yp
  linarith only [e',pp,hr]

theorem tangent_quadratic {r x y : ℚ} (hr : 1 < r) (xp : 0 < x) (yp : 0 < y)
    (curve : y^3-1 = r*(x^3-1)) : |tangentError r x y| ≤ 2*r^2*(x^3-1)^2 := by
  let A := (x-1)^2*(x+2)
  let B := (y-1)^2*(y+2)
  let W := 2*r^2*(x^3-1)^2
  have id : 3*tangentError r x y = r*A-B := by
    unfold tangentError A B
    linear_combination curve
  have ap : 0 ≤ r*A := mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
  have bp : 0 ≤ B := mul_nonneg (sq_nonneg _) (by linarith)
  have ar : r*A ≤ W := by
    have rpos : 0 ≤ r := by linarith
    have e₀ : r ≤ r^2 := by nlinarith only [mul_nonneg rpos (sub_nonneg.mpr hr.le)]
    have e₁ := mul_le_mul_of_nonneg_left (cubic_error_le x xp) rpos
    calc
      _ ≤ (2*(x^3-1)^2)*r := by simpa only [mul_comm] using e₁
      _ ≤ (2*(x^3-1)^2)*r^2 := mul_le_mul_of_nonneg_left e₀ (by positivity)
      _ = W := by unfold W; ring
  have br : B ≤ W := by
    have e := cubic_error_le y yp
    rw [curve,mul_pow] at e
    unfold B W
    simpa only [mul_assoc] using e
  have abs_le_w : |r*A-B| ≤ W := abs_le.mpr ⟨by linarith only [ap,br],by linarith only [bp,ar]⟩
  rw [←id,abs_mul,abs_of_pos (by norm_num : (0:ℚ) < 3)] at abs_le_w
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℚ)≤3)).trans abs_le_w

/-- Exact integer clearing with a common root denominator `Q`. The
anchor ratios share `W`, so their numerator `U` cancels from the floor. -/
theorem cleared_tangent_floor {D U V W Q B m n : ℤ}
    (dp : 0 < D) (up : 0 < U) (vp : 0 < V) (qp : 0 < Q) :
    let x := ((W*m:ℤ):ℚ)/(U*Q)
    let y := ((W*n:ℤ):ℚ)/(V*Q)
    let r := ((B*U^3:ℤ):ℚ)/(D*(V:ℚ)^3)
    tangentError r x y ≠ 0 → 1 ≤ ((D:ℚ)*V^3*Q)*|tangentError r x y| := by
  dsimp only
  intro nz
  have dq : 0 < (D:ℚ) := by exact_mod_cast dp
  have uq : 0 < (U:ℚ) := by exact_mod_cast up
  have vq : 0 < (V:ℚ) := by exact_mod_cast vp
  have qq : 0 < (Q:ℚ) := by exact_mod_cast qp
  let F : ℚ := (D:ℚ)*V^3*Q
  let J : ℤ := D*V^2*(W*n-V*Q)-B*U^2*(W*m-U*Q)
  let T := tangentError (((B*U^3:ℤ):ℚ)/(D*(V:ℚ)^3))
    (((W*m:ℤ):ℚ)/(U*Q)) (((W*n:ℤ):ℚ)/(V*Q))
  have Fp : 0 < F := by dsimp [F]; positivity
  have cleared : F*T = (J:ℚ) := by
    dsimp [F,T,J,tangentError]
    push_cast
    field_simp [dq.ne',uq.ne',vq.ne',qq.ne']
  have jn : J ≠ 0 := by
    intro jz
    rw [jz,Int.cast_zero] at cleared
    exact nz ((mul_eq_zero.mp cleared).resolve_left Fp.ne')
  change 1 ≤ F*|T|
  rw [← abs_of_pos Fp,← abs_mul,cleared]
  exact_mod_cast Int.one_le_abs jn

/-- On a compact portion away from a fixed center, even one exact cube
reading has a positive error independent of the rational height. -/
theorem cube_error_floor {x y U ε : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (xu : x ≤ U) (yu : y ≤ U) (gap : ε ≤ |x^3-y^3|) :
    ε ≤ 3*U^2 * |x-y| := by
  have h : x^3-y^3 = (x-y)*(x^2+x*y+y^2) := by ring
  have p : 0 ≤ x^2+x*y+y^2 := by positivity
  have up : 0 ≤ U := x0.trans xu
  have q : x^2+x*y+y^2 ≤ 3*U^2 := by
    have e₁ := pow_le_pow_left₀ x0 xu 2
    have e₂ := pow_le_pow_left₀ y0 yu 2
    have e₃ := mul_le_mul xu yu y0 up
    nlinarith only [e₁,e₂,e₃]
  rw [h,abs_mul,abs_of_nonneg p] at gap
  exact gap.trans (by rw [mul_comm (|x-y|)]; exact mul_le_mul_of_nonneg_right q (abs_nonneg _))

/-- A scaled difference of exact cubes gives a uniform lower bound on
root separation from the center. For the fractional readings `d` is the
product of two pole denominators and `k` a nonzero integer minor. -/
theorem scaled_cube_error_floor {x y d k e U W : ℝ}
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (xu : x ≤ U) (yu : y ≤ U)
    (slope : (x^3-y^3)*d = k*e) (db : |d| ≤ W) (kb : 1 ≤ |k|) :
    |e| ≤ 3*U^2*W*|x-y| := by
  have id := congrArg abs slope
  simp only [abs_mul] at id
  have rootFloor := cube_error_floor x0 y0 xu yu (le_refl |x^3-y^3|)
  calc
    |e| ≤ |k| * |e| := le_mul_of_one_le_left (abs_nonneg _) kb
    _ = |x^3-y^3| * |d| := id.symm
    _ ≤ (3*U^2 * |x-y|)*W :=
      mul_le_mul rootFloor db (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The nonzero error propagates through every nonconstant column reading. -/
theorem column_value_difference {M : Grid ℚ} {s t : ℚ} {j : I}
    (sn : poleDen M s ≠ 0) (tn : poleDen M t ≠ 0) :
    (colValue M t j-colValue M s j)*(poleDen M t*poleDen M s) =
      (M 0 0*M 1 j-M 0 j*M 1 0)*(t-s) := by
  unfold colValue
  field_simp [sn,tn]
  unfold poleDen
  ring

/-- Two exact cubes over one integer denominator have a common root
denominator with cube dividing that integer denominator. -/
theorem joint_cube_denominator {x y : ℚ} {m n d : ℤ}
    (ex : x^3 = (m:ℚ)/d) (ey : y^3 = (n:ℚ)/d) :
    (x.den.lcm y.den)^3 ∣ d.natAbs := by
  rw [← Nat.pow_lcm_pow,← Rat.den_pow,← Rat.den_pow,ex,ey]
  apply Nat.lcm_dvd
  · have e := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd m d)
    simpa only [Int.natAbs_natCast,Rat.divInt_eq_div] using e
  · have e := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d)
    simpa only [Int.natAbs_natCast,Rat.divInt_eq_div] using e

theorem tangent_gap {r x y F S δ : ℚ} (hr : 1 < r) (xp : 0 < x) (yp : 0 < y)
    (curve : y^3-1 = r*(x^3-1)) (fp : 0 ≤ F)
    (floor : 1 ≤ F*|tangentError r x y|) (small : |x^3-1| ≤ S*δ) :
    1 ≤ 2*F*r^2*S^2*δ^2 := by
  have b := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs,mul_pow] at b
  have t := tangent_quadratic hr xp yp curve
  calc
    1 ≤ F*|tangentError r x y| := floor
    _ ≤ F*(2*r^2*(x^3-1)^2) := mul_le_mul_of_nonneg_left t fp
    _ ≤ F*(2*r^2*(S^2*δ^2)) := by gcongr
    _ = _ := by ring

/-- Transfer to the height of the pole parameter. `q` budgets the cube
of the common denominator and `s` the normalized first response. -/
theorem height_sixth_floor {A Q r S δ K H : ℚ} {q s : ℕ}
    (ap : 0 ≤ A) (qp : 0 ≤ Q) (rp : 0 ≤ r) (sp : 0 ≤ S) (kp : 0 ≤ K)
    (small : 1 ≤ 2*A*Q*r^2*S^2*δ^2)
    (ha : A ≤ K^9) (hq : Q^3 ≤ K^q*H) (hr : r ≤ K^9) (hs : S ≤ K^s) :
    1 ≤ 8*K^(81+6*s+q)*H*δ^6 := by
  have e := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤1) small 3
  have qnon : 0 ≤ K^q*H := (pow_nonneg qp 3).trans hq
  rw [one_pow] at e
  calc
    1 ≤ (2*A*Q*r^2*S^2*δ^2)^3 := e
    _ = 8*A^3*r^6*S^6*Q^3*δ^6 := by ring
    _ ≤ 8*(K^9)^3*(K^9)^6*(K^s)^6*(K^q*H)*δ^6 := by
      gcongr
    _ = 8*K^(81+6*s+q)*H*δ^6 := by
      rw [show 81+6*s+q = 9*3+9*6+s*6+q by omega, pow_add,pow_add,pow_add]
      simp only [pow_mul]
      ring

/-- The nonvanishing, denominator clearing and quadratic error combine
for positive rational roots at an anchor, with a bound on the common
denominator supplied by the cubic readings. -/
theorem anchored_height_sixth_floor {D U V W Q B m n : ℤ} {S δ K H : ℚ} {q s : ℕ}
    (dp : 0 < D) (up : 0 < U) (vp : 0 < V) (qp : 0 < Q)
    (sp : 0 ≤ S) (kp : 0 ≤ K) (ha : (D:ℚ)*V^3 ≤ K^9) (hq : (Q:ℚ)^3 ≤ K^q*H) :
    let x := ((W*m:ℤ):ℚ)/(U*Q)
    let y := ((W*n:ℤ):ℚ)/(V*Q)
    let r := ((B*U^3:ℤ):ℚ)/(D*(V:ℚ)^3)
    1 < r → 0 < x → 0 < y → x ≠ 1 → y^3-1 = r*(x^3-1) →
      |x^3-1| ≤ S*δ → r ≤ K^9 → S ≤ K^s → 1 ≤ 8*K^(81+6*s+q)*H*δ^6 := by
  dsimp only
  intro hr xp yp xn curve small hrb hs
  have dq : 0 < (D:ℚ) := by exact_mod_cast dp
  have vq : 0 < (V:ℚ) := by exact_mod_cast vp
  have qq : 0 < (Q:ℚ) := by exact_mod_cast qp
  have fp : 0 ≤ (D:ℚ)*V^3*Q := by positivity
  have floor := cleared_tangent_floor dp up vp qp (tangent_ne hr yp xn curve)
  have gap := tangent_gap hr xp yp curve fp floor small
  rw [← mul_assoc 2 ((D:ℚ)*V^3) (Q:ℚ)] at gap
  exact height_sixth_floor (by positivity) qq.le (by linarith) sp kp gap ha hq hrb hs

#print axioms column_value_difference
#print axioms joint_cube_denominator
#print axioms tangent_gap
#print axioms height_sixth_floor
#print axioms lower_mark_values
#print axioms column_mark_values
#print axioms lower_mark_error
#print axioms integer_mark_separation
#print axioms tangent_ne
#print axioms tangent_quadratic
#print axioms cleared_tangent_floor
#print axioms cube_error_floor
#print axioms scaled_cube_error_floor
#print axioms anchored_height_sixth_floor

end OMA.SemiMagicCubes.WholeSquareCoreRealApproximation
