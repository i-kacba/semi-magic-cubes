import AxialGapSearch
import CubeRectangle

/-! The integer area of two consecutive secants on a translated cube-root curve. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantArea

open ResearchClaims

/-- A secant of y³=x³+V has slope strictly between the two endpoint values
x²/y². Clearing the cube differences proves both bounds over the integers. -/
private theorem slope {x X y Y V : ℤ} (hx : 0 < x) (hX : x < X) (hy : 0 < y)
    (hY : y < Y) (hV : 0 < V) (fx : y^3 = x^3+V) (fX : Y^3 = X^3+V) :
    (X-x)*x^2 < (Y-y)*y^2 ∧ (Y-y)*Y^2 < (X-x)*X^2 := by
  have cube := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun t : ℤ => t^3))
  have ratio : x*Y < X*y := by
    apply cube.lt_iff_lt.mp
    rw [mul_pow,mul_pow,fx,fX]
    nlinarith only [mul_pos (sub_pos.mpr (cube hX)) hV]
  let q := y^2+y*Y+Y^2
  have Xp := hx.trans hX
  have Yp := hy.trans hY
  have qp : 0 < q := by dsimp [q]; positivity
  have scale : (Y-y)*q = (X-x)*(x^2+x*X+X^2) := by
    dsimp [q]; linear_combination fX-fx
  have factors := mul_pos (sub_pos.mpr hX) (sub_pos.mpr ratio)
  have low : 0 < ((Y-y)*y^2-(X-x)*x^2)*q := calc
    0 < (X-x)*(X*y-x*Y)*(x*y+X*y+x*Y) := mul_pos factors (by positivity)
    _ = _ := by dsimp [q] at scale ⊢; linear_combination -(y^2)*scale
  have high : 0 < ((X-x)*X^2-(Y-y)*Y^2)*q := calc
    0 < (X-x)*(X*y-x*Y)*(X*Y+X*y+x*Y) := mul_pos factors (by positivity)
    _ = _ := by dsimp [q] at scale ⊢; linear_combination Y^2*scale
  exact ⟨sub_pos.mp (pos_of_mul_pos_left low qp.le), sub_pos.mp (pos_of_mul_pos_left high qp.le)⟩

/-- Oriented doubled triangle area of the points (xᵢ,yᵢ). -/
def area (x y : Fin 3 → ℤ) :=
  (x 1-x 0)*(y 2-y 1)-(x 2-x 1)*(y 1-y 0)

/-- Three positive integral points with a common positive vertical cube offset.
The area is positive and divisible by six, and the larger ordinate enters the upper bound. -/
theorem secant_area {x y : Fin 3 → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    (xpos : 0 < x 0) (ypos : 0 < y 0) {V : ℤ} (hV : 0 < V)
    (level : ∀ i, y i^3 = x i^3+V) :
    0 < area x y ∧ 6 ∣ area x y ∧
    area x y*(y 2)^2 < (x 1-x 0)*(x 2-x 1)*((x 2)^2-(x 0)^2) := by
  have i01 : (0 : Fin 3) < 1 := by decide
  have i12 : (1 : Fin 3) < 2 := by decide
  have x01 := hx i01
  have x12 := hx i12
  have y01 := hy i01
  have y12 := hy i12
  obtain ⟨lo₁, hi₁⟩ := slope xpos x01 ypos y01 hV (level 0) (level 1)
  obtain ⟨lo₂, hi₂⟩ := slope (xpos.trans x01) x12 (ypos.trans y01) y12 hV (level 1) (level 2)
  have mid : 0 < area x y*(y 1)^2 := by
    unfold area
    nlinarith only [mul_lt_mul_of_pos_left lo₂ (sub_pos.mpr x01),
      mul_lt_mul_of_pos_left hi₁ (sub_pos.mpr x12)]
  have nz := pos_of_mul_pos_left mid (sq_nonneg _)
  have m₁ := six_dvd_mixed_difference (x 0) (x 1) (y 0) (y 1)
    (by linarith only [level 0,level 1])
  have m₂ := six_dvd_mixed_difference (x 1) (x 2) (y 1) (y 2)
    (by linarith only [level 1,level 2])
  have dv : 6 ∣ area x y := by
    rw [show area x y = (x 2-x 1)*(x 1+y 0-x 0-y 1) - (x 1-x 0)*(x 2+y 1-x 1-y 2)
      by unfold area; ring]
    exact dvd_sub (dvd_mul_of_dvd_right m₁ _) (dvd_mul_of_dvd_right m₂ _)
  refine ⟨nz,dv,?_⟩
  have span : 0 ≤ (y 2)^2 - (y 0)^2 := by
    nlinarith only [mul_nonneg (sub_pos.mpr (y01.trans y12)).le
      (add_pos (ypos.trans (y01.trans y12)) ypos).le]
  unfold area
  nlinarith only [mul_lt_mul_of_pos_left hi₂ (sub_pos.mpr x01),
    mul_lt_mul_of_pos_left lo₁ (sub_pos.mpr x12),
    mul_nonneg (mul_pos (sub_pos.mpr x12) (sub_pos.mpr y01)).le span]

/-- A height bound using only the two extreme abscissae of the three integer points. -/
theorem two_rows {x y : Fin 3 → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    (xpos : 0 < x 0) (ypos : 0 < y 0) {V : ℤ} (hV : 0 < V)
    (level : ∀ i, y i^3 = x i^3+V) :
    24*(y 2)^2 < (x 0+x 2)*(x 2-x 0)^3 := by
  obtain ⟨pos,div,upper⟩ := secant_area hx hy xpos ypos hV level
  have six := Int.le_of_dvd pos div
  have x02 := hx (by decide : (0 : Fin 3) < 2)
  have s := sub_pos.mpr x02
  have total : 0 < x 0+x 2 := add_pos xpos (xpos.trans x02)
  have sq : 4*(x 1-x 0)*(x 2-x 1) ≤ (x 2-x 0)^2 := by
    nlinarith only [sq_nonneg ((x 1-x 0)-(x 2-x 1))]
  have large := mul_le_mul_of_nonneg_right sq (mul_pos s total).le
  nlinarith only [upper,large,mul_le_mul_of_nonneg_right six (sq_nonneg (y 2))]

/-- The upper right root and the span of the first row bound the largest root. -/
theorem horizontal {g : Grid ℤ} (hg : SortedRootGrid g) :
    12*(g 2 2)^2 < g 0 2*(g 0 2-g 0 0)^3 := by
  have c := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun t : ℤ => t^3))
  have ax : g 0 0 < g 0 2 := hg.2.2.1 0 (by decide)
  have vert : g 0 0 < g 2 0 := hg.2.2.2.1 0 (by decide)
  have h := two_rows (hg.2.2.1 0) (hg.2.2.1 2) (hg.2.1 0 0) (hg.2.1 2 0)
    (sub_pos.mpr (c vert)) (fun i => by linarith only [hg.2.2.2.2 2 i])
  have tight := mul_lt_mul_of_pos_right (show g 0 0+g 0 2 < 2*g 0 2 by omega) (pow_pos (sub_pos.mpr ax) 3)
  linarith only [h,tight]

/-- The corresponding first-column span bound. -/
theorem vertical {g : Grid ℤ} (hg : SortedRootGrid g) :
    12*(g 2 2)^2 < g 2 0*(g 2 0-g 0 0)^3 :=
  horizontal (AxialSearch.transpose_grid hg)

#print axioms secant_area
#print axioms two_rows
#print axioms horizontal
#print axioms vertical

end OMA.SemiMagicCubes.WholeSquareSecantArea
