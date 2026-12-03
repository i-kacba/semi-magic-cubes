import WitnessTripleContact
import Mathlib.NumberTheory.FLT.Three

/-! The conic through the node `m=1+x₀²(r²−1)` in the quotient plane `c+d=1`. -/

namespace OMA.WitnessCornerSurface

open WitnessTripleContact

def k (r : ℚ) : ℚ := r ^ 2 - 1
def m (r x : ℚ) : ℚ := 1 + k r * x ^ 2
def ell (r x : ℚ) : ℚ := k r * ((m r x) ^ 2 + m r x + 1)
def scale (r x : ℚ) : ℚ := x * ell r x

def a (r x : ℚ) : ℚ := (m r x + x) / 2
def b (r x : ℚ) : ℚ := (m r x - x) / 2
def c (x y : ℚ) : ℚ := (1 + x * y) / 2

def liftA (r : ℚ) : ℚ := k r ^ 3 / 3
def liftB (r : ℚ) : ℚ := k r * r ^ 2
def liftValue (r x : ℚ) : ℚ := r ^ 2 + liftB r * x ^ 2 + liftA r * x ^ 4

theorem rect_lift (r x y : ℚ) :
    a r x ^ 3 + b r x ^ 3 - c x y ^ 3 - c x (-y) ^ 3 =
      -3 / 4 * x ^ 2 * (y ^ 2 - liftValue r x) := by
  unfold a b c liftValue liftA liftB m k
  ring

theorem lift_two (x : ℚ) : liftValue 2 x = (2 + 3 * x ^ 2) ^ 2 := by
  unfold liftValue liftA liftB k
  ring

theorem delta (r x : ℚ) : m r x ^ 3 - 1 = x ^ 2 * ell r x := by
  unfold ell m
  ring

theorem ell_ne (r x : ℚ) (hr : k r ≠ 0) : ell r x ≠ 0 := by
  unfold ell
  exact mul_ne_zero hr (ne_of_gt (by nlinarith [sq_nonneg (m r x + 1 / 2)]))

def slopeNum (r x y : ℚ) : ℚ :=
  3 / 4 * (x * ell r x + 2 * ((m r x) ^ 2 - y) + x * (m r x - y ^ 2))

def outX (r x y : ℚ) : ℚ := slopeNum r x y - scale r x * c x y
def outY (r x y : ℚ) : ℚ := m r x * slopeNum r x y - scale r x * a r x

theorem slope_identity (r x y : ℚ) :
    x * slopeNum r x y = 3 * (m r x * a r x ^ 2 - c x y ^ 2) := by
  have h := delta r x
  unfold a c slopeNum
  linear_combination -3 / 4 * h

theorem section_gap (r x y : ℚ) (hr : k r ≠ 0) (hx : x ≠ 0) (hy : y ^ 2 = liftValue r x) :
    outY r x y ^ 3 - outX r x y ^ 3 = scale r x ^ 3 * (c x y ^ 3 - a r x ^ 3) := by
  have hdx : -b r x - a r x = -m r x := by unfold a b; ring
  have hdy : -c x (-y) - c x y = -1 := by unfold c; ring
  have hΔ : (-c x (-y) - c x y) ^ 3 - (-b r x - a r x) ^ 3 = x ^ 2 * ell r x := by
    rw [hdx, hdy, ← delta]
    ring
  have hd : x ^ 2 * ell r x ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (ell_ne r x hr)
  have hlam : slopeNum r x y = scale r x * lam (a r x) (c x y) (-b r x) (-c x (-y)) := by
    rw [lam, hdx, hdy]
    unfold scale
    have hden : (-1 : ℚ) ^ 3 - (-m r x) ^ 3 = x ^ 2 * ell r x := by
      rw [← delta]
      ring
    rw [hden, ← mul_div_assoc, eq_div_iff hd]
    linear_combination x * ell r x * slope_identity r x y
  have hrrect := rect_lift r x y
  rw [hy, sub_self, mul_zero] at hrrect
  have hoff : (-c x (-y)) ^ 3 - (-b r x) ^ 3 = c x y ^ 3 - a r x ^ 3 := by
    linear_combination hrrect
  have hthird := chord_third_point (K := ℚ) rfl hoff (by rw [hΔ]; exact hd)
  have hu : outX r x y = -scale r x * chordY (a r x) (c x y) (-b r x) (-c x (-y)) := by
    rw [outX, hlam, chordY, hdy]
    ring
  have hv : outY r x y = -scale r x * chordX (a r x) (c x y) (-b r x) (-c x (-y)) := by
    rw [outY, hlam, chordX, hdx]
    ring
  rw [hu, hv]
  linear_combination scale r x ^ 3 * hthird

/-- The two sign choices are a point and its group inverse on the difference curve. -/
def first (r x y : ℚ) (neg : Bool) : ℚ := if neg then -outY r x y else outX r x y
def second (r x y : ℚ) (neg : Bool) : ℚ := if neg then -outX r x y else outY r x y

theorem signed_section_gap (r x y : ℚ) (neg : Bool) (hr : k r ≠ 0) (hx : x ≠ 0)
    (hy : y ^ 2 = liftValue r x) :
    second r x y neg ^ 3 - first r x y neg ^ 3 = scale r x ^ 3 * (c x y ^ 3 - a r x ^ 3) := by
  cases neg <;> simp [first, second] <;> linear_combination section_gap r x y hr hx hy

def corner (r x y : ℚ) (row col : Bool) : ℚ :=
  first r x y row ^ 3 + first r x (-y) col ^ 3 - (scale r x * a r x) ^ 3

theorem boundary_corner (r y : ℚ) (row col : Bool) :
    corner r 0 y row col =
      ((if row then -1 else 1) * (3 / 2 * (1 - y))) ^ 3 +
      ((if col then -1 else 1) * (3 / 2 * (1 + y))) ^ 3 := by
  cases row <;> cases col <;> simp [corner, first, outY, outX, slopeNum, scale, m] <;> ring

/-- The homogeneous corner lift has no nonzero rational ordinate over the rational node direction. -/
theorem boundary_no_cube (r y z : ℚ) (row col : Bool) (hy1 : y ≠ 1) (hy2 : y ≠ -1)
    (hz : z ≠ 0) : corner r 0 y row col ≠ z ^ 3 := by
  rw [boundary_corner]
  apply fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  · cases row <;> intro h <;> simp at h <;> exact hy1 (by linarith)
  · cases col <;> intro h <;> simp at h <;> exact hy2 (by linarith)
  · exact hz

/-- The quartic lifts from the elliptic model by the displayed rational map. -/
theorem elliptic_lift (r U V : ℚ) (hr : r ≠ 0) (hD : U ^ 2 - 4 * r ^ 2 * liftA r ≠ 0)
    (hE : V ^ 2 = (U + liftB r) * (U ^ 2 - 4 * r ^ 2 * liftA r)) :
    let x := 2 * r * V / (U ^ 2 - 4 * r ^ 2 * liftA r)
    let y := U / (2 * r) * x ^ 2 - r
    y ^ 2 = liftValue r x := by
  let D := U ^ 2 - 4 * r ^ 2 * liftA r
  let x := 2 * r * V / D
  change (U / (2 * r) * x ^ 2 - r) ^ 2 = liftValue r x
  have hx : D * x ^ 2 = 4 * r ^ 2 * (U + liftB r) := by
    dsimp [x]
    field_simp
    rw [div_eq_iff (show D ≠ 0 from hD)]
    dsimp [D]
    linear_combination 4 * hE
  unfold liftValue
  field_simp
  dsimp [D] at hx
  linear_combination x ^ 2 * hx

/-- The singular lift at `r = 2` gives Euler's already-known line `p = 1`. -/
theorem lift_two_euler (q : ℚ) :
    aE 1 q = 6 * q * a 2 (-q) ∧ bE 1 q = 6 * q * b 2 (-q) ∧
      cE 1 q = 6 * q * c (-q) (2 + 3 * q ^ 2) ∧
      dE 1 q = 6 * q * c (-q) (-(2 + 3 * q ^ 2)) := by
  unfold aE bE cE dE mE a b c m k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem branch_separation (r : ℚ) :
    liftB r ^ 2 - 4 * r ^ 2 * liftA r = k r ^ 2 * r ^ 2 * (4 - r ^ 2) / 3 := by
  unfold liftA liftB k
  ring

/-- Clearing the original denominator leaves a cube factor at the node. -/
theorem corner_cube_factor (r x y : ℚ) (row col : Bool) (hr : k r ≠ 0) (hx : x ≠ 0) :
    (m r x ^ 3 - 1) ^ 3 *
      ((first r x y row / scale r x) ^ 3 + (first r x (-y) col / scale r x) ^ 3 - a r x ^ 3) =
      x ^ 3 * corner r x y row col := by
  have hs : scale r x ≠ 0 := mul_ne_zero hx (ell_ne r x hr)
  have hd : m r x ^ 3 - 1 = x * scale r x := by rw [delta]; unfold scale; ring
  rw [hd]
  unfold corner
  field_simp

end OMA.WitnessCornerSurface

#print axioms OMA.WitnessCornerSurface.rect_lift
#print axioms OMA.WitnessCornerSurface.lift_two
#print axioms OMA.WitnessCornerSurface.section_gap
#print axioms OMA.WitnessCornerSurface.signed_section_gap
#print axioms OMA.WitnessCornerSurface.boundary_no_cube
#print axioms OMA.WitnessCornerSurface.elliptic_lift
#print axioms OMA.WitnessCornerSurface.lift_two_euler
#print axioms OMA.WitnessCornerSurface.branch_separation
#print axioms OMA.WitnessCornerSurface.corner_cube_factor
