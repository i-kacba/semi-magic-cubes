import SuppliedShapeExclusion
import RectangleQuotientRank

/-!
# The eight-cube shape at every positive common scale, assuming `HesseOnlyPoint`

`RectangleQuotient.eight_ratio_point` turns one rectangle of the published eight-cube gap pattern
(horizontal `240597 L`, vertical `231536907 L`, ratio `64477/67`) into a point with `X > 0` on
`Y² = X³ + (201X + 1114151985772)²`. `RectangleQuotientRank.not_pos_of_hesse` excludes such a
point under `HesseOnlyPoint`. `RectangleQuotientRankTermination` proves `HesseOnlyPoint` and
restates both results without the hypothesis.
-/

namespace OMA.SemiMagicCubes.RectangleQuotientRankScale

open RectangleQuotient ShapeTranslate SuppliedShapeExclusion RectangleQuotientRank

/-- `HesseOnlyPoint` rules out a positive point on the `64477/67` quotient. -/
theorem not_positivePoint (hH : HesseOnlyPoint) : ¬ PositivePoint 64477 67 := by
  rintro ⟨X, Y, hX, hY⟩
  exact not_pos_of_hesse hH X Y (by linear_combination hY) hX

/-- The rectangle of `eight_ratio_point` does not exist at any positive common scale `L`. -/
theorem eight_scale_excluded (hH : HesseOnlyPoint) {x : Fin 3 → Fin 3 → ℚ} {L : ℚ} (hL : 0 < L)
    (ha : 0 < x 1 0)
    (hb : x 1 1 ^ 3 = x 1 0 ^ 3 + 240597 * L)
    (hc : x 2 0 ^ 3 = x 1 0 ^ 3 + 231536907 * L)
    (hd : x 2 1 ^ 3 = x 1 0 ^ 3 + 231536907 * L + 240597 * L) : False :=
  not_positivePoint hH (eight_ratio_point hL ha hb hc hd)

/-- Offsets of the published eight-cube shape: rows `0, 4118877, 235655784`, columns
`0, 240597, 1388224`. -/
def eightOffsets : Set ℚ :=
  {0, 240597, 1388224, 4118877, 4359474, 5507101, 235655784, 235896381, 237044008}

/-- No positive base and positive common scale make all nine offsets positive rational cubes.
Only the rectangle `4118877, 4359474, 235655784, 235896381` is used. -/
theorem eight_not_realizable (hH : HesseOnlyPoint) : ¬ Realizable eightOffsets := by
  intro h
  obtain ⟨r, hr⟩ := offset_mark h (o := 4118877) (m := 64477) (n := 67) (k := 3591)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [eightOffsets])
    (by norm_num [eightOffsets]) (by norm_num [eightOffsets]) (by norm_num [eightOffsets])
  exact not_positivePoint hH (mark_point (by norm_num) hr)

end OMA.SemiMagicCubes.RectangleQuotientRankScale

#print axioms OMA.SemiMagicCubes.RectangleQuotientRankScale.not_positivePoint
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankScale.eight_scale_excluded
#print axioms OMA.SemiMagicCubes.RectangleQuotientRankScale.eight_not_realizable
