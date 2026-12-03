import AxialGapSearch
import CubeRectangle

/-! Mixed root differences give explicit height bounds in terms of the two root spreads. -/

namespace OMA.SemiMagicCubes.SpreadHeight

open ResearchClaims

/-- For an ordered rectangle put s = b + c - a. Then (s - d) s < 2 (b - a) (c - a). -/
theorem rectangle_mixed_height {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hac : a < c)
    (hbd : b < d) (hcd : c < d) (hcube : a^3 + d^3 = b^3 + c^3) :
    (b+c-a-d)*(b+c-a) < 2*(b-a)*(c-a) := by
  let s := b+c-a
  let area := (b-a)*(c-a)
  let den := s^2+s*d+d^2
  have hs : 0 < s := by dsimp [s]; omega
  have hd : 0 < d := by omega
  have hden : 0 < den := by dsimp [den]; positivity
  have harea : 0 < area := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hac)
  have factor : (s-d)*den = 3*area*(b+c) := by
    dsimp [den,s,area]
    linear_combination -hcube
  have scale : 3*s*(b+c) < 2*den := by
    have ht : 0 < 2*d-b-c := by omega
    dsimp [den]
    nlinarith only [sq_nonneg (s-d), mul_pos hs ht]
  have scaled : ((s-d)*s)*den < (2*area)*den := calc
    _ = area*(3*s*(b+c)) := by linear_combination s*factor
    _ < area*(2*den) := mul_lt_mul_of_pos_left scale harea
    _ = _ := by ring
  have result : (s-d)*s < 2*area := by
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hn hden.le)) scaled
  simpa [s,area,mul_assoc] using result

/-- An adjacent rectangle contributes a positive multiple of six to its outer mixed difference. -/
theorem rectangle_mixed_at_least_six {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    6 ≤ g i l + g k j - g i j - g k l := by
  have cub := AxialSearch.rectangle hg i k j l
  have eq : g i j^3 + g k l^3 = g i l^3 + g k j^3 := by linarith only [cub]
  have pos : 0 < g i l + g k j - g i j - g k l :=
    mixed_difference_pos _ _ _ _ (hg.2.1 i j) (hg.2.2.1 i hjl) (hg.2.2.2.1 j hik) eq
  obtain ⟨t, ht⟩ := six_dvd_mixed_difference _ _ _ _ eq
  omega

private theorem sum_steps (f : Fin 3 → ℤ) (t : ℤ)
    (h01 : t ≤ f 0 - f 1) (h12 : t ≤ f 1 - f 2) {j k : Fin 3} (hjk : j < k) :
    t*((k.val : ℤ)-j.val) ≤ f j - f k := by
  have choices : (j = 0 ∧ k = 1) ∨ (j = 0 ∧ k = 2) ∨ (j = 1 ∧ k = 2) := by
    revert hjk
    decide +revert
  rcases choices with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;> omega

/-- Each of the adjacent rectangles inside the chosen rectangle contributes at least six. -/
theorem mixed_at_least_six_area {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    6*((k.val : ℤ)-i.val)*((l.val : ℤ)-j.val) ≤ g i l+g k j-g i j-g k l := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have perColumn {u w : Fin 3} (huw : u < w) :
      6*((k.val : ℤ)-i.val) ≤ (g k u-g i u)-(g k w-g i w) := by
    have a := rectangle_mixed_at_least_six hg h01 huw
    have b := rectangle_mixed_at_least_six hg h12 huw
    have c := sum_steps (fun t => g t w - g t u) 6 (by linarith only [a]) (by linarith only [b]) hik
    linarith only [c]
  have bound := sum_steps (fun t => g k t - g i t) _ (perColumn h01) (perColumn h12) hjl
  linarith only [bound]

theorem outer_mixed_at_least_24 {g : Grid ℤ} (hg : SortedRootGrid g) :
    24 ≤ g 0 2 + g 2 0 - g 0 0 - g 2 2 := by
  simpa using mixed_at_least_six_area hg (by decide : (0 : Fin 3) < 2) (by decide : (0 : Fin 3) < 2)

/-- The number of elementary rectangles multiplies the spread bound. -/
theorem rectangle_spread_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    3*((k.val : ℤ)-i.val)*((l.val : ℤ)-j.val)*(g i l+g k j-g i j) <
      (g i l-g i j)*(g k j-g i j) := by
  have cub := AxialSearch.rectangle hg i k j l
  have rect := rectangle_mixed_height (hg.2.1 i j) (hg.2.2.1 i hjl) (hg.2.2.2.1 j hik)
    (hg.2.2.2.1 l hik) (hg.2.2.1 k hjl)
    (show g i j^3 + g k l^3 = g i l^3 + g k j^3 by linarith only [cub])
  have hs : 0 ≤ g i l+g k j-g i j := by
    have hp := hg.2.1 k j
    have hrow := hg.2.2.1 i hjl
    omega
  have prod := mul_le_mul_of_nonneg_right (mixed_at_least_six_area hg hik hjl) hs
  linarith only [prod, rect]

/-- Both sides must spread out as the height of the largest root grows. -/
theorem outer_spread_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    let a := g 0 0
    let h := g 0 2 - a
    let v := g 2 0 - a
    12*(a+h+v) < h*v ∧ 12*(g 2 2+24) < h*v := by
  dsimp only
  have lt02 : (0 : Fin 3) < 2 := by decide
  have rect := rectangle_spread_bound hg lt02 lt02
  norm_num at rect
  have m := outer_mixed_at_least_24 hg
  constructor <;> linarith only [rect, m]

/-- A sublinear growth hypothesis for the spread product gives an explicit height bound.
Writing the larger exponent as p + r + 1 avoids any division or real powers. -/
theorem height_of_spread_growth {g : Grid ℤ} (hg : SortedRootGrid g) (p r : ℕ) (C : ℤ)
    (growth : ((g 0 2-g 0 0)*(g 2 0-g 0 0))^(p+(r+1)) ≤ C*(g 2 2)^p) :
    12^(p+(r+1))*(g 2 2)^(r+1) < C := by
  let Z := g 2 2
  let A := (g 0 2-g 0 0)*(g 2 0-g 0 0)
  have hz : 0 < Z := hg.2.1 2 2
  have spread : 12*(Z+24) < A := (outer_spread_bound hg).2
  have low : 12*Z < A := by omega
  have powers : (12*Z)^(p+(r+1)) < A^(p+(r+1)) := by gcongr
  change A^(p+(r+1)) ≤ C*Z^p at growth
  have h := powers.trans_le growth
  rw [mul_pow, pow_add Z p (r+1)] at h
  change 12^(p+(r+1))*Z^(r+1) < C
  by_contra! hn
  have hp := mul_le_mul_of_nonneg_right hn (pow_pos hz p).le
  linarith only [h, hp]

#print axioms rectangle_mixed_height
#print axioms mixed_at_least_six_area
#print axioms outer_mixed_at_least_24
#print axioms rectangle_spread_bound
#print axioms outer_spread_bound
#print axioms height_of_spread_growth

end OMA.SemiMagicCubes.SpreadHeight
