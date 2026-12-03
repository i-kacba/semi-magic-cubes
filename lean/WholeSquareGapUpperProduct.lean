import WholeSquareTransversalSumHeight
import WholeSquareFarArmSteps

/-! Exact size comparisons for the six-gap product using the two far lines.
The smallest ordinary step for each gap is on its far line. The four
norms incident to the largest root have quadratic size in that root. -/
namespace OMA.SemiMagicCubes.WholeSquareGapUpperProduct

open ResearchClaims WholeSquareOuterSpanFloor

private def chordProduct (a b z : ℤ) : ℤ :=
  (b^3-a^3)*(z^3-a^3)*(z^3-b^3)

private def vandermonde (a b z : ℤ) : ℤ :=
  (b-a)*(z-a)*(z-b)

def farProduct (g : Grid ℤ) : ℤ :=
  vandermonde (g 0 2) (g 1 2) (g 2 2) *
  vandermonde (g 2 0) (g 2 1) (g 2 2)

def weightedFarProduct (g : Grid ℤ) : ℤ :=
  farProduct g * (g 1 2 * g 2 1)^2

theorem far_column_shortest {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k : Fin 3} (ik : i < k) (c : Fin 3) : g k 2-g i 2 ≤ g k c-g i c := by
  rcases lt_or_eq_of_le (Fin.le_last c) with hc | rfl
  · have eq : g i c^3+g k 2^3 = g i 2^3+g k c^3 := by
      linarith only [AxialSearch.rectangle hg i k c 2]
    have h := mixed_difference_pos _ _ _ _ (hg.2.1 i c)
      (hg.2.2.1 i hc) (hg.2.2.2.1 c ik) eq
    change 0 < g i 2 + g k c - g i c - g k 2 at h
    omega
  · exact le_rfl

theorem far_row_shortest {g : Grid ℤ} (hg : SortedRootGrid g)
    {j l : Fin 3} (jl : j < l) (r : Fin 3) : g 2 l-g 2 j ≤ g r l-g r j :=
  far_column_shortest (AxialSearch.transpose_grid hg) jl r

/-- At any of the three positions, the ordinary step times the square of
its larger endpoint is within a factor three of the same cube gap. -/
theorem relative_column_steps {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k : Fin 3} (ik : i < k) (c : Fin 3) :
    (g k 2-g i 2)*(g k 2)^2 ≤ 3*(g k c-g i c)*(g k c)^2 ∧
    (g k c-g i c)*(g k c)^2 ≤ 3*(g k 2-g i 2)*(g k 2)^2 := by
  have far := WholeSquareFarArmSteps.gap_bounds (hg.2.1 i 2) (hg.2.2.2.1 2 ik)
  have near := WholeSquareFarArmSteps.gap_bounds (hg.2.1 i c) (hg.2.2.2.1 c ik)
  have e : g k 2^3-g i 2^3 = g k c^3-g i c^3 := by
    linarith only [AxialSearch.rectangle hg i k c 2]
  exact ⟨far.1.le.trans (e.symm ▸ near.2),near.1.le.trans (e ▸ far.2)⟩

theorem relative_row_steps {g : Grid ℤ} (hg : SortedRootGrid g)
    {j l : Fin 3} (jl : j < l) (r : Fin 3) :
    (g 2 l-g 2 j)*(g 2 l)^2 ≤ 3*(g r l-g r j)*(g r l)^2 ∧
    (g r l-g r j)*(g r l)^2 ≤ 3*(g 2 l-g 2 j)*(g 2 l)^2 :=
  relative_column_steps (AxialSearch.transpose_grid hg) jl r

private theorem factor_bounds {a b z : ℤ} (ha : 0 < a) (ab : a < b) (bz : b < z) :
    vandermonde a b z * (z^4*b^2) ≤ chordProduct a b z ∧
    chordProduct a b z ≤ 27*(vandermonde a b z * (z^4*b^2)) := by
  have ⟨abl,abu⟩ := WholeSquareFarArmSteps.gap_bounds ha ab
  have ⟨azl,azu⟩ := WholeSquareFarArmSteps.gap_bounds ha (ab.trans bz)
  have ⟨bzl,bzu⟩ := WholeSquareFarArmSteps.gap_bounds (ha.trans ab) bz
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have abp := sub_nonneg.mpr (cube.monotone ab.le)
  have azp := sub_nonneg.mpr (cube.monotone (ab.trans bz).le)
  have bzp := sub_nonneg.mpr (cube.monotone bz.le)
  have p := sub_pos.mpr ab
  have q := sub_pos.mpr (ab.trans bz)
  have r := sub_pos.mpr bz
  constructor
  · calc
      _ = ((b-a)*b^2)*((z-a)*z^2)*((z-b)*z^2) := by unfold vandermonde; ring
      _ ≤ _ := by unfold chordProduct; gcongr
  · calc
      chordProduct a b z ≤ (3*(b-a)*b^2)*(3*(z-a)*z^2)*(3*(z-b)*z^2) := by
        unfold chordProduct
        gcongr
      _ = _ := by unfold vandermonde; ring

private theorem axis_eq {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ s, SixGaps.gap g s) = chordProduct (g 0 2) (g 1 2) (g 2 2) := by
  have far i k : g k 0^3-g i 0^3 = g k 2^3-g i 2^3 := by
    linarith only [AxialSearch.rectangle hg i k 0 2]
  rw [Fin.prod_univ_three]
  change (g 1 0^3-g 0 0^3)*(g 2 0^3-g 0 0^3)*(g 2 0^3-g 1 0^3) = _
  rw [far 0 1,far 0 2,far 1 2]
  rfl

theorem delta_eq_far_chords {g : Grid ℤ} (hg : SortedRootGrid g) :
    SixGaps.gapProduct g =
      chordProduct (g 0 2) (g 1 2) (g 2 2) * chordProduct (g 2 0) (g 2 1) (g 2 2) := by
  have h : SortedRootGrid (SixGaps.transpose g) := AxialSearch.transpose_grid hg
  rw [SixGaps.gapProduct,axis_eq hg,axis_eq h]
  rfl

/-- Keeping the two middle endpoints gives a two-sided estimate with
the same monomial and a grid-independent ratio of constants. -/
theorem weighted_far_bounds {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^8 * weightedFarProduct g ≤ SixGaps.gapProduct g ∧
    SixGaps.gapProduct g ≤ 729 * (g 2 2)^8 * weightedFarProduct g := by
  have v := factor_bounds (hg.2.1 0 2) (hg.2.2.2.1 2 (by decide : (0 : Fin 3) < 1))
    (hg.2.2.2.1 2 (by decide : (1 : Fin 3) < 2))
  have h := factor_bounds (hg.2.1 2 0) (hg.2.2.1 2 (by decide : (0 : Fin 3) < 1))
    (hg.2.2.1 2 (by decide : (1 : Fin 3) < 2))
  have vpos : 0 ≤ vandermonde (g 0 2) (g 1 2) (g 2 2) :=
    mul_nonneg (mul_nonneg
      (sub_nonneg.mpr ((hg.2.2.2.1 2).monotone (by decide : (0 : Fin 3) ≤ 1)))
      (sub_nonneg.mpr ((hg.2.2.2.1 2).monotone (by decide : (0 : Fin 3) ≤ 2))))
      (sub_nonneg.mpr ((hg.2.2.2.1 2).monotone (by decide : (1 : Fin 3) ≤ 2)))
  have hpos : 0 ≤ vandermonde (g 2 0) (g 2 1) (g 2 2) :=
    mul_nonneg (mul_nonneg
      (sub_nonneg.mpr ((hg.2.2.1 2).monotone (by decide : (0 : Fin 3) ≤ 1)))
      (sub_nonneg.mpr ((hg.2.2.1 2).monotone (by decide : (0 : Fin 3) ≤ 2))))
      (sub_nonneg.mpr ((hg.2.2.1 2).monotone (by decide : (1 : Fin 3) ≤ 2)))
  let V := vandermonde (g 0 2) (g 1 2) (g 2 2) * ((g 2 2)^4*(g 1 2)^2)
  let H := vandermonde (g 2 0) (g 2 1) (g 2 2) * ((g 2 2)^4*(g 2 1)^2)
  have Vp : 0 ≤ V := by dsimp [V]; positivity
  have Hp : 0 ≤ H := by dsimp [H]; positivity
  have eq : (g 2 2)^8 * weightedFarProduct g = V*H := by
    unfold weightedFarProduct farProduct V H
    ring
  rw [delta_eq_far_chords hg,eq]
  constructor
  · exact mul_le_mul v.1 h.1 Hp (Vp.trans v.1)
  · calc
      _ ≤ (27*V)*(27*H) := mul_le_mul v.2 h.2 (Hp.trans h.1) (by positivity)
      _ = 729*(V*H) := by ring
      _ = _ := by rw [← eq]; ring

theorem weighted_far_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : weightedFarProduct g ≤ C*(g 2 2)^5) : g 2 2 < (729*C)^3 := by
  apply WholeSquareTransversalSum.Height.thirteenth_cutoff hg
  calc
    _ ≤ 729*(g 2 2)^8 * weightedFarProduct g := (weighted_far_bounds hg).2
    _ ≤ 729*(g 2 2)^8 * (C*(g 2 2)^5) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by ring

/-- The factor omitted by replacing both adjacent gaps by their span is
exactly their balance. -/
theorem axis_balance {x y : ℤ} (xp : 0 ≤ x) (yp : 0 ≤ y) :
    min x y * (x+y)^2 ≤ 2*(x*(x+y)*y) ∧
    x*(x+y)*y ≤ min x y * (x+y)^2 ∧
    4*(x*(x+y)*y) ≤ (x+y)^3 := by
  have p := add_nonneg xp yp
  have m : 0 ≤ min x y := le_min xp yp
  constructor
  · have e : min x y*(x+y) ≤ 2*x*y := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (min_le_left x y)) yp,
        mul_nonneg (sub_nonneg.mpr (min_le_right x y)) xp]
    simpa only [show min x y*(x+y)^2 = (min x y*(x+y))*(x+y) by ring,
      show 2*(x*(x+y)*y) = (2*x*y)*(x+y) by ring] using mul_le_mul_of_nonneg_right e p
  constructor
  · rcases min_choice x y with h | h <;> rw [h] <;> nlinarith only
      [mul_nonneg xp (mul_nonneg xp p),mul_nonneg yp (mul_nonneg yp p)]
  · nlinarith only [mul_nonneg (sq_nonneg (x-y)) p]

/-- If the middle endpoint of one far line is small, retain the first
gap on that line along with the cubic budget for the perpendicular span.
Transpose the grid for the other orientation. -/
theorem mixed_middle_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*SixGaps.gapProduct g ≤ SixGaps.gap g 0 * (g 2 2)^6 * (g 1 2)^9 := by
  let Z := g 2 2
  let B := g 1 2
  let A := g 0 2
  let x := B^3-A^3
  let y := Z^3-B^3
  let u := g 2 1^3-g 2 0^3
  let v := Z^3-g 2 1^3
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have ap : 0 < A := hg.2.1 0 2
  have bp : 0 < B := hg.2.1 1 2
  have zp : 0 < Z := hg.2.1 2 2
  have xp : 0 ≤ x := sub_nonneg.mpr (cube.monotone ((hg.2.2.2.1 2).monotone (by decide)))
  have yp : 0 ≤ y := sub_nonneg.mpr (cube.monotone ((hg.2.2.2.1 2).monotone (by decide)))
  have up : 0 ≤ u := sub_nonneg.mpr (cube.monotone ((hg.2.2.1 2).monotone (by decide)))
  have vp : 0 ≤ v := sub_nonneg.mpr (cube.monotone ((hg.2.2.1 2).monotone (by decide)))
  have xeq : SixGaps.gap g 0 = x := by
    change g 1 0^3-g 0 0^3 = g 1 2^3-g 0 2^3
    linarith only [AxialSearch.rectangle hg 0 1 0 2]
  have V : x+y ≤ Z^3 := by dsimp [x,y]; linarith only [pow_pos ap 3]
  have H : u+v ≤ B^3 := by
    have e := cube.monotone ((hg.2.2.2.1 2).monotone (by decide : (0 : Fin 3) ≤ 1))
    dsimp [u,v,Z,B]
    linarith only [e,hg.2.2.2.2 2 2,pow_pos (hg.2.1 0 0) 3]
  have vert : x*(x+y)*y ≤ x*Z^6 := by
    calc
      _ ≤ x*(Z^3)*(Z^3) := by gcongr; linarith only [V,xp]
      _ = _ := by ring
  have hor : 4*(u*(u+v)*v) ≤ B^9 := (axis_balance up vp).2.2.trans
    ((pow_le_pow_left₀ (add_nonneg up vp) H 3).trans_eq (by ring))
  rw [delta_eq_far_chords hg,xeq]
  calc
    _ = (x*(x+y)*y)*(4*(u*(u+v)*v)) := by unfold chordProduct; dsimp [x,y,u,v,A,B,Z]; ring
    _ ≤ (x*Z^6)*B^9 := mul_le_mul vert hor (by positivity) (by positivity)
    _ = _ := rfl

private theorem axis_step_square {a b z : ℤ} (ab : a < b) (bz : b < z) :
    (z-b)^2 ≤ vandermonde a b z := by
  have p : 0 ≤ z-b := sub_nonneg.mpr bz.le
  have e : z-b ≤ (b-a)*(z-a) := calc
    _ ≤ z-a := by omega
    _ ≤ (b-a)*(z-a) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ b-a by omega)
        (sub_nonneg.mpr (ab.trans bz).le)
  calc
    _ = (z-b)*(z-b) := by ring
    _ ≤ ((b-a)*(z-a))*(z-b) := mul_le_mul_of_nonneg_right e p
    _ = _ := rfl

/-- The central rectangle alone makes the product of ordinary far
Vandermondes at least quadratic in the largest root. -/
theorem far_product_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^2 ≤ 25*farProduct g := by
  let Z := g 2 2
  let x := Z-g 1 2
  let y := Z-g 2 1
  have zpos : 0 < Z := hg.2.1 2 2
  have t := WholeSquareFarArmSteps.both_incident hg
    (by decide : (1:Fin 3) < 2) (by decide : (1:Fin 3) < 2)
  change Z ≤ 5*y*x at t
  have v : x^2 ≤ vandermonde (g 0 2) (g 1 2) Z :=
    axis_step_square (hg.2.2.2.1 2 (by decide : (0:Fin 3) < 1))
      (hg.2.2.2.1 2 (by decide : (1:Fin 3) < 2))
  have h : y^2 ≤ vandermonde (g 2 0) (g 2 1) Z :=
    axis_step_square (hg.2.2.1 2 (by decide : (0:Fin 3) < 1))
      (hg.2.2.1 2 (by decide : (1:Fin 3) < 2))
  calc
    _ ≤ (5*y*x)^2 := pow_le_pow_left₀ zpos.le t 2
    _ = 25*(x^2*y^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul v h (sq_nonneg _) ((sq_nonneg _).trans v)) (by decide)

theorem linear_far_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : farProduct g ≤ C*g 2 2) : g 2 2 ≤ 25*C := by
  apply le_of_mul_le_mul_right _ (hg.2.1 2 2)
  calc
    _ = (g 2 2)^2 := by ring
    _ ≤ 25*farProduct g := far_product_floor hg
    _ ≤ 25*(C*g 2 2) := mul_le_mul_of_nonneg_left cap (by decide)
    _ = _ := by ring

theorem balanced_middle_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (v : g 2 2 ≤ 2*g 1 2) (h : g 2 2 ≤ 2*g 2 1) :
    (g 2 2)^14 ≤ 400*SixGaps.gapProduct g := by
  let Z := g 2 2
  let B := g 1 2
  let C := g 2 1
  have zpos : 0 < Z := hg.2.1 2 2
  have W := far_product_floor hg
  have scale : Z^2 ≤ 4*(B*C) := by
    calc
      _ = Z*Z := by ring
      _ ≤ (2*B)*(2*C) := mul_le_mul v h zpos.le (zpos.le.trans v)
      _ = _ := by ring
  have b := pow_le_pow_left₀ (sq_nonneg Z) scale 2
  calc
    _ = Z^8*(Z^2*((Z^2)^2)) := by ring
    _ ≤ Z^8*((25*farProduct g)*((4*(B*C))^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul W b (by positivity) ((sq_nonneg _).trans W)) (by positivity)
    _ = 400*(Z^8*weightedFarProduct g) := by unfold weightedFarProduct; dsimp [B,C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_far_bounds hg).1 (by decide)

/-- The short opposite span has two integral steps ending at Z. Even
in the case of one small middle endpoint, this forces it above the
two-thirds power scale. -/
theorem middle_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    2*(g 2 2)^2 < (g 1 2)^3 := by
  have p := WholeSquareFarArmSteps.gap_bounds (hg.2.1 2 0)
    (hg.2.2.1 2 (by decide : (0 : Fin 3) < 2))
  have one := hg.2.2.1 2 (by decide : (0 : Fin 3) < 1)
  have two := hg.2.2.1 2 (by decide : (1 : Fin 3) < 2)
  have steps : 2 ≤ g 2 2 - g 2 0 := by omega
  have q := mul_le_mul_of_nonneg_right steps (sq_nonneg (g 2 2))
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have ends := cube.monotone ((hg.2.2.2.1 2).monotone (by decide : (0 : Fin 3) ≤ 1))
  linarith only [p.1,q,ends,hg.2.2.2.2 2 2,pow_pos (hg.2.1 0 0) 3]

theorem small_middle_span {g : Grid ℤ} (hg : SortedRootGrid g)
    (small : 2*g 1 2 ≤ g 2 2) :
    8*horizontalSpan g ≤ (g 2 2)^3 ∧ 7*horizontalSpan g ≤ verticalSpan g := by
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have e := cube.monotone ((hg.2.2.2.1 2).monotone (by decide : (0 : Fin 3) ≤ 1))
  have b := cube.monotone small
  rw [mul_pow] at b
  unfold horizontalSpan verticalSpan
  constructor <;> nlinarith only [b,e,hg.2.2.2.2 2 2,pow_pos (hg.2.1 0 0) 3]

/-- On either side of aspect ratio seven, a middle root below half the
height can occur only on the axis with the larger span. -/
theorem balanced_aspect_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (v : verticalSpan g < 7*horizontalSpan g) (h : horizontalSpan g < 7*verticalSpan g) :
    (g 2 2)^14 ≤ 400*SixGaps.gapProduct g := by
  apply balanced_middle_floor hg
  · by_contra! small
    exact v.not_ge (small_middle_span hg small.le).2
  · by_contra! small
    have t : SortedRootGrid (SixGaps.transpose g) := AxialSearch.transpose_grid hg
    exact h.not_ge (small_middle_span t small.le).2

/-- Even the mixed upper estimator exceeds the target exponent on each
unbounded height profile consistent with these unconditional floors. -/
theorem mixed_estimator_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    307200*(g 2 2)^40 < (SixGaps.gap g 0 * (g 2 2)^6 * (g 1 2)^9)^3 := by
  let Z := g 2 2
  let B := g 1 2
  let X := SixGaps.gap g 0
  have zp : 0 < Z := hg.2.1 2 2
  have raw := WholeSquareSharpAxialGap.horizontal_bound (AxialSearch.transpose_grid hg)
    0 0 1 (by decide)
  change 972*(Z-1)^4 < X^3 at raw
  have axis := (WholeSquareSharpAxialGap.fourth_bound
    (WholeSquareSharpAxialGap.nine_le_largest hg)).trans raw
  have m := pow_le_pow_left₀ (show 0 ≤ 2*Z^2 by positivity) (middle_floor hg).le 9
  have z18 := pow_pos zp 18
  have scaled := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right axis z18)
    (show 0 < (2*Z^2)^9 by positivity)
  calc
    _ = (600*Z^4)*Z^18*(2*Z^2)^9 := by ring
    _ < X^3*Z^18*(2*Z^2)^9 := scaled
    _ ≤ X^3*Z^18*(B^3)^9 := mul_le_mul_of_nonneg_left m
      (mul_nonneg ((show 0 ≤ 600*Z^4 by positivity).trans axis.le) z18.le)
    _ = _ := by ring

#print axioms far_column_shortest
#print axioms far_row_shortest
#print axioms relative_column_steps
#print axioms relative_row_steps
#print axioms delta_eq_far_chords
#print axioms weighted_far_bounds
#print axioms weighted_far_cutoff
#print axioms axis_balance
#print axioms mixed_middle_bound
#print axioms far_product_floor
#print axioms linear_far_cutoff
#print axioms balanced_middle_floor
#print axioms middle_floor
#print axioms small_middle_span
#print axioms balanced_aspect_floor
#print axioms mixed_estimator_floor

end OMA.SemiMagicCubes.WholeSquareGapUpperProduct
