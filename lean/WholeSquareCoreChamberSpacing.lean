import WholeSquareCoreRealApproximation
import WholeSquareFixedCoreEnumeration
import WholeSquareRelativeContentIncidence

/-! Denominator and spacing tests at the rational upper endpoint of a fixed core fibre. -/
namespace OMA.SemiMagicCubes.WholeSquareCoreChamberSpacing

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquarePhysicalScale (rowScale crossGcd cell_factors)
open WholeSquareFixedCoreFibre (rowCoordinates coreMatrix cubeMatrix)
open WholeSquareRelativeContentHeight (numerator)
open WholeSquarePlaneFibreEffectivity (parameterHeight)

def rootParameter (g : Grid ℤ) : ℚ := (rowScale g 0 : ℚ) / rowScale g 1

private theorem scale_pos {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) :
    0 < rowScale g i ∧ 0 < crossGcd g i j := by
  have p := Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'
  rw [cell_factors hg.1 hg.2] at p
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff] at p ⊢
  exact ⟨p.1.1,p.2⟩

theorem reduced_denominator {g : Grid ℤ} (hg : g ∈ candidates) :
    (rootParameter g).den = numerator (rowScale g 1) (rowScale g 0) := by
  have bp : (rowScale g 1 : ℤ) ≠ 0 := by exact_mod_cast (scale_pos hg 1 0).1.ne'
  unfold rootParameter numerator
  rw [← Int.cast_natCast (rowScale g 0), ← Int.cast_natCast (rowScale g 1),
    ← Rat.divInt_eq_div, Rat.den_divInt, if_neg bp]
  simp [Int.gcd, Nat.gcd_comm]

theorem pole_denominator {g : Grid ℤ} (hg : g ∈ candidates) :
    (rowCoordinates g 1).den = numerator (rowScale g 1) (rowScale g 0)^3 := by
  change ((rootParameter g)^3).den = _
  rw [Rat.den_pow, reduced_denominator hg]

/-- A bound for the denominator alone suffices at fixed cores. -/
theorem parameter_root_bound {g : Grid ℤ} (hg : g ∈ candidates) {C : ℕ}
    (cap : ∀ i j, coreMatrix g i j ≤ C) :
    (g 2 2).natAbs^3 ≤ (rowCoordinates g 1).den^4 * C^15 := by
  have h := WholeSquareRelativeContentIncidence.height_one_ratio hg (by decide : (0 : Fin 3)<1) cap
  rw [pole_denominator hg]
  calc
    _ ≤ _ := Nat.pow_le_pow_left h 3
    _ = _ := by ring

/-- A rational upper bound for the width in the cube-root coordinate. -/
theorem root_window {g : Grid ℤ} (hg : g ∈ candidates) {a b : ℚ} (bp : 0 < b)
    (row : ∀ j, cubeMatrix (coreMatrix g) 2 j =
      a*cubeMatrix (coreMatrix g) 0 j+b*cubeMatrix (coreMatrix g) 1 j) :
    let c := coreMatrix g
    let r := (c 1 2 : ℚ)/c 0 2
    let w := (c 2 2 : ℚ)^3 / (b*c 0 2*(c 1 2 : ℚ)^2)
    rootParameter g < r ∧ r-rootParameter g < w := by
  let c := coreMatrix g
  let s := rootParameter g
  let r := (c 1 2:ℚ)/c 0 2
  have cp (i j : Fin 3) : (0:ℚ) < c i j := by exact_mod_cast (scale_pos hg i j).2
  have sp : 0 < s := div_pos (by exact_mod_cast (scale_pos hg 0 0).1)
    (by exact_mod_cast (scale_pos hg 1 0).1)
  have rp : 0 < r := div_pos (cp 1 2) (cp 0 2)
  obtain ⟨left,right⟩ := WholeSquareFixedCoreFibre.core_parameter_chamber hg bp row
  change -a/b < s^3 at left
  change s^3 < (c 1 2:ℚ)^3/(c 0 2:ℚ)^3 at right
  rw [←div_pow] at right
  have sr : s < r := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp right
  have left' := (div_lt_iff₀ bp).mp left
  have slope := row 2
  change (c 2 2:ℚ)^3 = a*(c 0 2:ℚ)^3 + b*(c 1 2:ℚ)^3 at slope
  have cube : b*((c 1 2:ℚ)^3-(s*(c 0 2:ℚ))^3) < (c 2 2:ℚ)^3 := by
    rw [slope,mul_pow]
    nlinarith only [mul_pos (show 0<a+b*s^3 by linarith only [left']) (pow_pos (cp 0 2) 3)]
  have ds : 0 < (c 1 2:ℚ)-s*(c 0 2:ℚ) := by
    exact sub_pos.mpr ((lt_div_iff₀ (cp 0 2)).mp sr)
  have extra := mul_nonneg (mul_nonneg bp.le ds.le)
    (show 0 ≤ (s*(c 0 2:ℚ))*(c 1 2:ℚ)+(s*(c 0 2:ℚ))^2 by positivity)
  refine ⟨sr, (lt_div_iff₀ (mul_pos (mul_pos bp (cp 0 2)) (pow_pos (cp 1 2) 2))).mpr ?_⟩
  change (r-s)*(b*(c 0 2:ℚ)*(c 1 2:ℚ)^2) < _
  have re : r*(c 0 2:ℚ) = c 1 2 := div_mul_cancel₀ _ (cp 0 2).ne'
  nlinarith only [cube, extra, congrArg (fun z : ℚ => b*z*(c 1 2:ℚ)^2) re]

private theorem separated {s t : ℚ} (st : s < t) :
    1 ≤ ((s.den:ℚ)*t.den)*(t-s) := by
  have h := WholeSquareCoreRealApproximation.integer_mark_separation
    (a:=s.num) (b:=(s.den:ℤ)) (c:=t.num) (d:=(t.den:ℤ))
    (by exact_mod_cast s.den_pos) (by exact_mod_cast t.den_pos)
    (by simpa only [Int.cast_natCast,Rat.num_div_den] using st)
  simpa only [Int.cast_natCast,Rat.num_div_den] using h

/-- The window and the determinant between a lift and its rational endpoint
give a core-dependent lower bound for the loop numerator. -/
theorem denominator_floor {g : Grid ℤ} (hg : g ∈ candidates) {a b : ℚ} (bp : 0 < b)
    (row : ∀ j, cubeMatrix (coreMatrix g) 2 j =
      a*cubeMatrix (coreMatrix g) 0 j+b*cubeMatrix (coreMatrix g) 1 j) :
    let c := coreMatrix g
    b*(c 1 2:ℚ)^2 < ((rootParameter g).den:ℚ)*(c 2 2:ℚ)^3 := by
  let c := coreMatrix g
  let s := rootParameter g
  let r := (c 1 2:ℚ)/c 0 2
  obtain ⟨sr,win⟩ := root_window hg bp row
  have cp (i j : Fin 3) : (0:ℚ) < c i j := by exact_mod_cast (scale_pos hg i j).2
  have ds : (0:ℚ)<s.den := by exact_mod_cast s.den_pos
  have sep := WholeSquareCoreRealApproximation.integer_mark_separation
    (a:=s.num) (b:=(s.den:ℤ)) (c:=(c 1 2:ℤ)) (d:=(c 0 2:ℤ))
    (by exact_mod_cast s.den_pos) (by exact_mod_cast (scale_pos hg 0 2).2)
    (by simpa only [Int.cast_natCast,Rat.num_div_den] using sr)
  simp only [Int.cast_natCast,Rat.num_div_den] at sep
  change 1 ≤ ((s.den:ℚ)*c 0 2)*(r-s) at sep
  have w := (lt_div_iff₀ (mul_pos (mul_pos bp (cp 0 2)) (pow_pos (cp 1 2) 2))).mp win
  change (r-s)*(b*(c 0 2:ℚ)*(c 1 2:ℚ)^2) < (c 2 2:ℚ)^3 at w
  have lo := mul_le_mul_of_nonneg_right sep (mul_pos bp (pow_pos (cp 1 2) 2)).le
  have hi := mul_lt_mul_of_pos_left w ds
  change b*(c 1 2:ℚ)^2 < (s.den:ℚ)*(c 2 2:ℚ)^3
  linarith only [lo,hi]

/-- At fixed cores a window narrower than the spacing of two reduced
fractions contains at most one primitive grid with denominator at most B. -/
theorem unique_in_window {g h : Grid ℤ} (hg : g ∈ candidates) (hh : h ∈ candidates)
    (same : coreMatrix g = coreMatrix h) {a b : ℚ} (bp : 0 < b)
    (row : ∀ j, cubeMatrix (coreMatrix g) 2 j =
      a*cubeMatrix (coreMatrix g) 0 j+b*cubeMatrix (coreMatrix g) 1 j)
    {B : ℕ} (bg : (rootParameter g).den ≤ B) (bh : (rootParameter h).den ≤ B)
    (thin : (B:ℚ)^2*(coreMatrix g 2 2:ℚ)^3 ≤
      b*coreMatrix g 0 2*(coreMatrix g 1 2:ℚ)^2) : g = h := by
  let c := coreMatrix g
  let r := (c 1 2:ℚ)/c 0 2
  let w := (c 2 2:ℚ)^3/(b*c 0 2*(c 1 2:ℚ)^2)
  have cp (i j : Fin 3) : (0:ℚ) < c i j := by exact_mod_cast (scale_pos hg i j).2
  have rowh := row
  rw [same] at rowh
  obtain ⟨gu,gl⟩ := root_window hg bp row
  obtain ⟨hu,hl⟩ := root_window hh bp rowh
  rw [←same] at hu hl
  have thin' : (B:ℚ)^2*w ≤ 1 := by
    dsimp only [w]
    rw [←mul_div_assoc,div_le_iff₀ (mul_pos (mul_pos bp (cp 0 2)) (pow_pos (cp 1 2) 2)),one_mul]
    exact thin
  have noPair (s t : ℚ) (ds : s.den ≤ B) (dt : t.den ≤ B)
      (hs : r-s < w) (ht : t < r) : ¬ s<t := by
    intro st
    have dprod : ((s.den:ℚ)*t.den) ≤ (B:ℚ)^2 := by
      rw [pow_two]
      exact_mod_cast Nat.mul_le_mul ds dt
    have small : t-s < w := by linarith only [ht,hs]
    have db : (0:ℚ) < (B:ℚ)^2 := by
      have bp' : (0:ℚ)<B := by exact_mod_cast s.den_pos.trans_le ds
      positivity
    have sep := (separated st).trans (mul_le_mul_of_nonneg_right dprod (sub_pos.mpr st).le)
    exact (not_lt_of_ge sep) ((mul_lt_mul_of_pos_left small db).trans_le thin')
  have e := le_antisymm (le_of_not_gt (noPair _ _ bh bg hl gu))
    (le_of_not_gt (noPair _ _ bg bh gl hu))
  apply WholeSquareFixedCoreFibre.parameter_determines_grid hg hh same
  exact congrArg (fun x : ℚ => x^3) e

#print axioms reduced_denominator
#print axioms pole_denominator
#print axioms parameter_root_bound
#print axioms root_window
#print axioms denominator_floor
#print axioms unique_in_window

end OMA.SemiMagicCubes.WholeSquareCoreChamberSpacing
