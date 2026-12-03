import ResearchClaims

/-! A rational elliptic quotient for cube rectangles with a prescribed ratio of gaps. -/

namespace OMA.SemiMagicCubes.RectangleQuotient

/-- An affine point with positive abscissa on the quotient for vertical-to-horizontal
ratio `m/n`. The two points at abscissa zero are present for every ratio. -/
def PositivePoint (m n : ℚ) : Prop :=
  ∃ X Y : ℚ, 0 < X ∧ Y^2 = X^3 + (3*n*X + 4*n*m^2)^2

def abscissa (m r : ℚ) : ℚ := 4*m^2*r/(r-1)^2

/-- The specific abscissa supplied by a rectangle, including its product ratio. -/
def IsMark (m n r : ℚ) : Prop :=
  0 < r ∧ r < 1 ∧ ∃ Y : ℚ, Y^2 = (abscissa m r)^3 + (3*n*abscissa m r + 4*n*m^2)^2

theorem from_products {m n t r : ℚ} (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hr1 : r < 1)
    (pair : r^3 * (t + m/n) * (t + m/n + 1) = t*(t+1)) :
    IsMark m n r := by
  let w := 2*(r^3-1)*t + (2*(m/n)+1)*r^3 - 1
  have disc : w^2 = (r^3-1)^2 + 4*(m/n)^2*r^3 := by
    dsimp [w]
    linear_combination 4*(r^3-1)*pair
  have scaled : n^2*w^2 = n^2*(r^3-1)^2 + 4*m^2*r^3 := by
    rw [disc]
    field_simp
  have d : r-1 ≠ 0 := sub_ne_zero.mpr hr1.ne
  refine ⟨hr, hr1, 4*n*m^2*w/(r-1)^3, ?_⟩
  unfold abscissa
  field_simp [d]
  linear_combination scaled

/-- Shared endpoints force a rational point on a curve depending only on the ratio.
The common positive scale `L` and the base cube `a³` are unrestricted. -/
theorem rectangle_mark {a b c d m n L : ℚ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L)
    (hb : b^3 = a^3 + n*L) (hc : c^3 = a^3 + m*L)
    (hd : d^3 = a^3 + m*L + n*L) : IsMark m n (a*b/(c*d)) := by
  have cubeMono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have ab : a < b := cubeMono.lt_iff_lt.mp (by linarith [mul_pos hn hL])
  have ac : a < c := cubeMono.lt_iff_lt.mp (by linarith [mul_pos hm hL])
  have bd : b < d := cubeMono.lt_iff_lt.mp (by linarith [mul_pos hm hL])
  have bp := ha.trans ab
  have cp := ha.trans ac
  have dp := bp.trans bd
  let h := n*L
  have hp : 0 < h := mul_pos hn hL
  have bnorm : a^3/h+1 = b^3/h := by field_simp [h]; linarith
  have cnorm : a^3/h+m/n = c^3/h := by
    dsimp [h]; field_simp; linarith
  have dnorm : a^3/h+m/n+1 = d^3/h := by
    dsimp [h]; field_simp; linarith
  apply from_products (t := a^3/h) (r := a*b/(c*d)) hm hn (by positivity)
    ((div_lt_one (mul_pos cp dp)).mpr (mul_lt_mul_of_pos_right ac bp |>.trans
      (mul_lt_mul_of_pos_left bd cp)))
  rw [bnorm, dnorm, cnorm]
  field_simp

theorem rectangle_point {a b c d m n L : ℚ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L)
    (hb : b^3 = a^3 + n*L) (hc : c^3 = a^3 + m*L)
    (hd : d^3 = a^3 + m*L + n*L) : PositivePoint m n := by
  obtain ⟨hr, hr1, Y, hY⟩ := rectangle_mark ha hm hn hL hb hc hd
  refine ⟨_, Y, div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1.ne)), hY⟩

/-- Every chosen row pair and column pair supplies the same criterion. -/
theorem grid_ratio_point {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} {m n L : ℚ} (hm : 0 < m) (hn : 0 < n) (hL : 0 < L)
    (horizontal : x 0 l^3-x 0 j^3=n*L) (vertical : x k 0^3-x i 0^3=m*L) :
    PositivePoint m n := by
  apply rectangle_point (a := x i j) (b := x i l) (c := x k j) (d := x k l)
    (L := L) (hx.2.1 _ _) hm hn hL <;>
    linarith only [horizontal, vertical, hx.2.2.2.2 i j, hx.2.2.2.2 i l,
      hx.2.2.2.2 k j, hx.2.2.2.2 k l]

/-- The lower two rows and left two columns of the eight-cube gap pattern use
horizontal increment 240597 and vertical increment 231536907. -/
theorem eight_ratio_point {x : Fin 3 → Fin 3 → ℚ} {L : ℚ} (hL : 0 < L)
    (ha : 0 < x 1 0)
    (hb : x 1 1^3 = x 1 0^3 + 240597*L)
    (hc : x 2 0^3 = x 1 0^3 + 231536907*L)
    (hd : x 2 1^3 = x 1 0^3 + 231536907*L + 240597*L) :
    PositivePoint 64477 67 := by
  apply rectangle_point (a := x 1 0) (b := x 1 1) (c := x 2 0) (d := x 2 1)
    (L := 3591*L) ha (by norm_num) (by norm_num) (by positivity) <;> linarith

#print axioms from_products
#print axioms rectangle_mark
#print axioms rectangle_point
#print axioms grid_ratio_point
#print axioms eight_ratio_point

end OMA.SemiMagicCubes.RectangleQuotient
