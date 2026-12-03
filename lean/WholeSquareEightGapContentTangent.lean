import WholeSquarePellStripChord

/-! A positive rational pair above the Pell rectangle, obtained by doubling
twice on the cubic difference curve and reflecting the second tangent. -/
namespace OMA.SemiMagicCubes.WholeSquareEightGapContent

open WholeSquarePellRectangle (a c vertical growth_and_units)

private def tangentX (x y : ℚ) : ℚ := x*(x^3-2*y^3)/(x^3+y^3)
private def tangentY (x y : ℚ) : ℚ := y*(y^3-2*x^3)/(x^3+y^3)

private theorem tangent_diff (x y : ℚ) (hd : x^3+y^3 ≠ 0) :
    tangentY x y ^ 3 - tangentX x y ^ 3 = y^3-x^3 := by
  unfold tangentX tangentY
  rw [div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero _ hd)]
  ring

private theorem cube_strict : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)

theorem normalized_vertical_pair {s : ℚ} (hs : 17/10 ≤ s ∧ s ≤ 9/5) :
    ∃ z w : ℚ, 2 < z ∧ z < w ∧ w ≤ 8 ∧ w^3-z^3=s^3-1 := by
  let u := (2*s^3-1)/(1+s^3)
  let t := (s^3-2)/(1+s^3)
  let v := s*t
  have hs0 : 0 < s := by linarith only [hs.1]
  have sl : 49/10 ≤ s^3 := by
    have := cube_strict.monotone hs.1
    norm_num at this
    linarith
  have sh : s^3 ≤ 6 := by
    have := cube_strict.monotone hs.2
    norm_num at this
    linarith
  have hd : 0 < 1+s^3 := by linarith only [sl]
  have huLo : 7/5 < u := (lt_div_iff₀ hd).2 (by linarith only [sl])
  have huHi : u ≤ 8/5 := (div_le_iff₀ hd).2 (by linarith only [sh])
  have htLo : 29/59 ≤ t := (le_div_iff₀ hd).2 (by linarith only [sl])
  have htHi : t ≤ 4/7 := (div_le_iff₀ hd).2 (by linarith only [sh])
  have hvLo : 5/6 ≤ v := calc
    _ ≤ (17/10)*(29/59) := by norm_num
    _ ≤ v := mul_le_mul hs.1 htLo (by norm_num) hs0.le
  have hvHi : v ≤ 11/10 := calc
    v ≤ (9/5)*(4/7) := mul_le_mul hs.2 htHi (by linarith only [htLo]) (by norm_num)
    _ ≤ _ := by norm_num
  have hv0 : 0 < v := by linarith only [hvLo]
  have hden : 0 < u^3-v^3 := sub_pos.mpr (cube_strict (by linarith only [hvHi,huLo]))
  let z := v*(v^3+2*u^3)/(u^3-v^3)
  let w := u*(u^3+2*v^3)/(u^3-v^3)
  have he : z=2*v+3*v^4/(u^3-v^3) := by
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hsmall : 1/3 < 3*v^4/(u^3-v^3) := by
    apply (lt_div_iff₀ hden).2
    have h₁ := cube_strict.monotone huHi
    have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 5/6) hvLo 4
    nlinarith only [h₁,h₂,pow_nonneg hv0.le 3]
  have hz : 2 < z := by linarith only [he,hsmall,hvLo]
  have hw : w ≤ 8 := by
    apply (div_le_iff₀ hden).2
    have ud := cube_strict.monotone huLo.le
    have vd := cube_strict.monotone hvHi
    have uu := cube_strict.monotone huHi
    have u0 : 0 ≤ u := by linarith only [huLo]
    have num : u*(u^3+2*v^3) ≤ (8/5)*((8/5 : ℚ)^3+2*(11/10 : ℚ)^3) :=
      mul_le_mul huHi (by linarith only [uu,vd]) (by positivity) (by norm_num)
    nlinarith only [num,ud,vd]
  have firstX : tangentX 1 s = -u := by
    simp only [tangentX,u,one_pow,one_mul]
    rw [show 1-2*s^3=-(2*s^3-1) by ring, neg_div]
  have firstY : tangentY 1 s = v := by
    simp [tangentY,v,t,mul_div_assoc]
  have de : (-u)^3+v^3=-(u^3-v^3) := by ring
  have d2 : (-u)^3+v^3 ≠ 0 := by
    rw [de]
    exact neg_ne_zero.mpr hden.ne'
  have secondX : tangentX (-u) v = -w := by
    dsimp only [tangentX,w]
    rw [de,div_neg]
    exact congrArg (fun q : ℚ => -(q/(u^3-v^3))) (by ring)
  have secondY : tangentY (-u) v = -z := by
    dsimp only [tangentY,z]
    rw [de,div_neg]
    exact congrArg (fun q : ℚ => -(q/(u^3-v^3))) (by ring)
  have gap₁ := tangent_diff 1 s (by simpa using hd.ne')
  rw [firstX,firstY] at gap₁
  have gap₂ := tangent_diff (-u) v d2
  rw [secondX,secondY] at gap₂
  have gap : w^3-z^3=s^3-1 := by linear_combination gap₁+gap₂
  have posGap : 0 < s^3-1 := by linarith only [sl]
  rw [← gap] at posGap
  exact ⟨z,w,hz,cube_strict.lt_iff_lt.mp (sub_pos.mp posGap),hw,gap⟩

theorem pell_ratio {n : ℕ} (hn : 336 ≤ n) :
    17*a n ≤ 10*c n ∧ 10*c n ≤ 18*a n := by
  cases n with
  | zero => omega
  | succ k =>
    have ha : a (k+1)=2*a k+c k+6 := by simp [a,c,WholeSquarePellRectangle.corners]
    have hc : c (k+1)=3*a k+2*c k+15 := by simp [a,c,WholeSquarePellRectangle.corners]
    have big := (growth_and_units k).1
    obtain ⟨lo,hi⟩ := WholeSquarePellStrip.span_ratio (by omega : 4 ≤ k)
    rw [ha,hc]
    omega

theorem third_rational_column (n : ℕ) (hn : 336 ≤ n) :
    ∃ l m : ℚ, 2*(a n : ℚ) < l ∧ l < m ∧ m ≤ 8*(a n : ℚ) ∧ m^3-l^3=(vertical n : ℚ) := by
  let A : ℚ := a n
  let C : ℚ := c n
  have a0 : (0 : ℤ)<a n := by have := (growth_and_units n).1; omega
  have ha : 0 < A := by dsimp [A]; exact_mod_cast a0
  obtain ⟨lo,hi⟩ := pell_ratio hn
  have lo' : 17*A ≤ 10*C := by dsimp [A,C]; exact_mod_cast lo
  have hi' : 10*C ≤ 18*A := by dsimp [A,C]; exact_mod_cast hi
  have H : 17/10 ≤ C/A ∧ C/A ≤ 9/5 :=
    ⟨(le_div_iff₀ ha).2 (by linarith only [lo']), (div_le_iff₀ ha).2 (by linarith only [hi'])⟩
  obtain ⟨z,w,hz,hzw,hw,gap⟩ := normalized_vertical_pair H
  refine ⟨A*z,A*w,?_,mul_lt_mul_of_pos_left hzw ha,?_,?_⟩
  · simpa only [mul_comm A 2] using mul_lt_mul_of_pos_left hz ha
  · simpa only [mul_comm A 8] using mul_le_mul_of_nonneg_left hw ha.le
  · simp only [vertical, Int.cast_sub, Int.cast_pow]
    change (A*w)^3-(A*z)^3=C^3-A^3
    calc
      _ = A^3*(w^3-z^3) := by ring
      _ = _ := by rw [gap]; field_simp [ha.ne']

#print axioms normalized_vertical_pair
#print axioms pell_ratio
#print axioms third_rational_column

end OMA.SemiMagicCubes.WholeSquareEightGapContent
