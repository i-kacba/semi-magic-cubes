import RootDeterminantUpper

/-! A pointwise bound for the relative mixed minor of the cube-root kernel. -/
namespace OMA.SemiMagicCubes.WholeSquareSharpMixedArea

open RootDeterminantUpper (Φ P P_values cube_rpow)

private theorem root_pos {s : ℝ} (hs : 0 < s) : 0 < Φ 0 s := by
  simpa only [Φ,P,Nat.cast_zero,sub_zero,one_mul] using
    (Real.rpow_pos_of_pos hs ((1 : ℝ)/3))

private theorem root_cube {s : ℝ} (hs : 0 < s) : (Φ 0 s)^3 = s := by
  simp only [Φ,P,Nat.cast_zero,sub_zero,one_mul]
  rw [← Real.rpow_natCast,← Real.rpow_mul hs.le]
  norm_num

theorem root_strict {s t : ℝ} (hs : 0 < s) (h : s < t) : Φ 0 s < Φ 0 t := by
  apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).lt_iff_lt.mp
  rw [root_cube hs,root_cube (hs.trans h)]
  exact h

private theorem phi_two {s : ℝ} (hs : 0 < s) : Φ 2 s = (-2/9)*((Φ 0 s)^5)⁻¹ := by
  change P 2*s^((1 : ℝ)/3-(↑(2 : ℕ) : ℝ)) = _
  rw [P_values.2.1]
  congr 1
  conv_lhs => rw [← root_cube hs]
  exact cube_rpow (root_pos hs) 1

private theorem rectangle_positive {a b c d : ℝ} (ha : 0 < a) (ab : a < b) (ac : a < c)
    (cubeEq : a^3+d^3=b^3+c^3) : 0 < b+c-a-d := by
  have id : (b+c-a)^3-d^3 = 3*(b-a)*(c-a)*(b+c) := by
    linear_combination -cubeEq
  have prod := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ)<3) (sub_pos.mpr ab))
    (sub_pos.mpr ac)) (add_pos (ha.trans ab) (ha.trans ac))
  have p := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).lt_iff_lt.mp (sub_pos.mp (id ▸ prod))
  exact sub_pos.mpr p

/-- The area minor is bounded by the mixed difference times the far root. -/
theorem rectangle_area {a b c d : ℝ} (ha : 0 < a) (ab : a < b) (ac : a < c)
    (bd : b < d) (cd : c < d) (cubeEq : a^3+d^3=b^3+c^3) :
    0 < b*c-a*d ∧ 2*(b*c-a*d) < 3*d*(b+c-a-d) := by
  let t := b+c
  let s := a+d
  let η := b+c-a-d
  let D := b*c-a*d
  have ep : 0 < η := rectangle_positive ha ab ac cubeEq
  have st : s < t := by dsimp [s,t,η] at *; linarith only [ep]
  have dt : d < t := by dsimp [s] at st; linarith only [st,ha]
  have td : t < 2*d := by dsimp [t]; linarith only [bd,cd]
  have dp : 0 < d := (ha.trans ab).trans bd
  have tp := dp.trans dt
  have id : 3*D*t = η*((s+t)*t+a^2-a*d+d^2) := by
    dsimp [D,s,t,η]
    linear_combination cubeEq
  have q : a^2-a*d+d^2 ≤ d^2 := by
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ((ab.trans bd).le))]
  have first : (s+t)*t+a^2-a*d+d^2 ≤ 2*t^2+d^2 := by
    nlinarith only [q,mul_nonneg (sub_nonneg.mpr st.le) tp.le]
  have second : 2*(2*t^2+d^2) < 9*d*t := by
    nlinarith only [mul_pos (sub_pos.mpr td) (show 0 < 4*t-d by linarith only [dt,tp])]
  have h := mul_lt_mul_of_pos_left (show 2*((s+t)*t+a^2-a*d+d^2) < 9*d*t by
    linarith only [first,second]) ep
  have area : 2*D < 3*d*η := lt_of_mul_lt_mul_right (by
    nlinarith only [id,h]) tp.le
  have pq : (b*c)^3-(a*d)^3 = (b^3-a^3)*(c^3-a^3) := by
    linear_combination -a^3*cubeEq
  have cube := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have pos := mul_pos (sub_pos.mpr (cube ab)) (sub_pos.mpr (cube ac))
  have rootLt := cube.lt_iff_lt.mp (sub_pos.mp (pq ▸ pos))
  exact ⟨sub_pos.mpr rootLt,area⟩

/-- The mixed difference over a cube-coordinate rectangle. -/
noncomputable def rectMixed (x X y Y : ℝ) : ℝ :=
  Φ 0 (x+Y)+Φ 0 (X+y)-Φ 0 (x+y)-Φ 0 (X+Y)

private theorem rect_pos {x X y Y : ℝ} (h : 0 < x+y) (hx : x < X) (hy : y < Y) :
    0 < rectMixed x X y Y := by
  have h1 : 0 < x+Y := by linarith only [h,hy]
  have h2 : 0 < X+y := by linarith only [h,hx]
  have h3 : 0 < X+Y := by linarith only [h,hx,hy]
  apply rectangle_positive (root_pos h) (root_strict h (by linarith only [hy]))
    (root_strict h (by linarith only [hx]))
  rw [root_cube h,root_cube h1,root_cube h2,root_cube h3]
  ring

/-- Extending both sides in both coordinates can only increase the mixed difference. -/
theorem rect_le {a x X A b y Y B : ℝ} (h : 0 < a+b)
    (ax : a < x) (xx : x < X) (xa : X < A)
    (by' : b < y) (yy : y < Y) (yb : Y < B) :
    rectMixed x X y Y ≤ rectMixed a A b B := by
  have s1 := rect_pos h ax (by linarith only [by',yy,yb] : b < B)
  have s2 := rect_pos (show 0 < X+b by linarith only [h,ax,xx]) xa
    (by linarith only [by',yy,yb] : b < B)
  have s3 := rect_pos (show 0 < x+b by linarith only [h,ax]) xx by'
  have s4 := rect_pos (show 0 < x+Y by linarith only [h,ax,by',yy]) xx yb
  unfold rectMixed at s1 s2 s3 s4 ⊢
  linarith only [s1,s2,s3,s4]

private theorem ratio_defect {a b c d : ℝ} (ha : 0 < a) (ab : a < b) (ac : a < c)
    (bd : b < d) (cd : c < d) (cubeEq : a^3+d^3=b^3+c^3) :
    0 ≤ 1-(a*d/(b*c))^5 ∧ 2*a*(1-(a*d/(b*c))^5) < 15*(b+c-a-d) := by
  obtain ⟨pp,area⟩ := rectangle_area ha ab ac bd cd cubeEq
  let D := b*c-a*d
  let r := a*d/(b*c)
  have dp := (ha.trans ab).trans bd
  have ap := mul_pos ha dp
  have bp := mul_pos (ha.trans ab) (ha.trans ac)
  have rp : 0 ≤ r := div_nonneg ap.le bp.le
  have r1 : r ≤ 1 := (div_le_one bp).mpr (sub_pos.mp pp).le
  have factor : 1-r^5 ≤ 5*(1-r) := by
    have H (n : ℕ) : r^n ≤ 1 := pow_le_one₀ rp r1
    have sum : 1+r+r^2+r^3+r^4 ≤ 5 := by linarith only [r1,H 2,H 3,H 4]
    calc
      _ = (1-r)*(1+r+r^2+r^3+r^4) := by ring
      _ ≤ 5*(1-r) := by
        rw [mul_comm 5 (1-r)]
        exact mul_le_mul_of_nonneg_left sum (sub_nonneg.mpr r1)
  have eq : 1-r = D/(b*c) := by
    dsimp [r,D]
    rw [sub_div,div_self bp.ne']
  have est : 1-r ≤ D/(a*d) := eq.le.trans
    (div_le_div_of_nonneg_left pp.le ap (sub_pos.mp pp).le)
  refine ⟨sub_nonneg.mpr (pow_le_one₀ rp r1),?_⟩
  change 2*a*(1-r^5) < _
  calc
    _ ≤ (2*a)*(5*(1-r)) := mul_le_mul_of_nonneg_left factor (by positivity)
    _ ≤ (2*a)*(5*(D/(a*d))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left est (by norm_num)) (by positivity)
    _ = (10*a*D)/(a*d) := by ring
    _ < _ := (div_lt_iff₀ ap).2 (by
      nlinarith only [mul_lt_mul_of_pos_left area (show 0 < 5*a by positivity)])

/-- The pointwise weighted minor is negative when the weight uses an upper
bound for the mixed difference of the evaluation rectangle. -/
theorem weighted_kernel_neg {x X y Y a S : ℝ} (ha : 0 < a) (h : 0 < x+y)
    (hx : x < X) (hy : y < Y) (aα : a ≤ Φ 0 (x+y)) (outer : rectMixed x X y Y ≤ S) :
    (1-15*S/(2*a))*Φ 2 (x+y)*Φ 2 (X+Y)-Φ 2 (x+Y)*Φ 2 (X+y) < 0 := by
  let α := Φ 0 (x+y)
  let β := Φ 0 (x+Y)
  let γ := Φ 0 (X+y)
  let d := Φ 0 (X+Y)
  have h1 : 0 < x+Y := by linarith only [h,hy]
  have h2 : 0 < X+y := by linarith only [h,hx]
  have h3 : 0 < X+Y := by linarith only [h,hx,hy]
  have ap : 0 < α := root_pos h
  have bp : 0 < β := root_pos h1
  have cp : 0 < γ := root_pos h2
  have dp : 0 < d := root_pos h3
  have ab : α < β := root_strict h (by linarith only [hy])
  have ac : α < γ := root_strict h (by linarith only [hx])
  have bd : β < d := root_strict h1 (by linarith only [hx])
  have cd : γ < d := root_strict h2 (by linarith only [hy])
  have cubeEq : α^3+d^3=β^3+γ^3 := by
    dsimp [α,β,γ,d]
    rw [root_cube h,root_cube h1,root_cube h2,root_cube h3]
    ring
  let r := α*d/(β*γ)
  obtain ⟨dr,small⟩ := ratio_defect ap ab ac bd cd cubeEq
  have estimate : 2*a*(1-r^5) < 15*S := by
    calc
      _ ≤ 2*α*(1-r^5) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left aα (by norm_num)) dr
      _ < 15*rectMixed x X y Y := small
      _ ≤ _ := mul_le_mul_of_nonneg_left outer (by norm_num)
  have w : 1-15*S/(2*a) < r^5 := by
    have e := (lt_div_iff₀ (show 0 < 2*a by positivity)).2
      (show (1-r^5)*(2*a) < 15*S by simpa only [mul_comm (1-r^5)] using estimate)
    linarith only [e]
  have φneg {s : ℝ} (hs : 0 < s) : Φ 2 s < 0 := by
    rw [phi_two hs]
    exact mul_neg_of_neg_of_pos (by norm_num) (inv_pos.mpr (pow_pos (root_pos hs) 5))
  have diag := mul_pos_of_neg_of_neg (φneg h) (φneg h3)
  have eq : Φ 2 (x+Y)*Φ 2 (X+y) = r^5*(Φ 2 (x+y)*Φ 2 (X+Y)) := by
    rw [phi_two h,phi_two h1,phi_two h2,phi_two h3]
    change ((-2/9 : ℝ)*(β^5)⁻¹)*((-2/9)*(γ^5)⁻¹) =
      (α*d/(β*γ))^5*(((-2/9)*(α^5)⁻¹)*((-2/9)*(d^5)⁻¹))
    field_simp [ap.ne',bp.ne',cp.ne',dp.ne']
  rw [eq]
  have e := mul_lt_mul_of_pos_right w diag
  nlinarith only [e]

#print axioms rectangle_area
#print axioms rect_le
#print axioms weighted_kernel_neg

end OMA.SemiMagicCubes.WholeSquareSharpMixedArea
