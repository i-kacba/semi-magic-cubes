import TwistedCubicIdealStrip
import TwistedCubicIdeal100
import TwistedCubicIdeal103
import TwistedCubicIdeal123
import TwistedCubicIdeal133
import TwistedCubicIdeal300

/-! Assemble the certified ideals with the finite strip classification. -/
namespace OMA.SemiMagicCubes.TwistedCubicIdealClosure

open TwistedCubicProp3 TwistedCubicStripSymmetry TwistedCubicIdealStrip
open TwistedCubicIdealNormalize

/-- In the real chart, the ordinary strip is confined to pattern 300
and to its explicit normalized quadratic ordinate. -/
theorem real_residual {w : Fin 4 → ℂ} {p : Pattern}
    (ad : Adm w) (vp : valid p) (rows : ∀ i, i ≠ 3 → Row w i (p i)) :
    ∃ s : Equiv.Perm (Fin 4), s 3 = 3 ∧
      let v := normalize (fun i => w (s.symm i))
      Adm v ∧ Sys v 3 0 0 ∧ 3*(v 3).im^2+4*(v 3).im-3=0 := by
  obtain ⟨s, hs, va, vr⟩ := remaining_pattern TwistedCubicIdeal100.no_admissible
    TwistedCubicIdeal103.no_admissible TwistedCubicIdeal123.no_admissible
    TwistedCubicIdeal133.no_admissible ad vp rows
  let u : Fin 4 → ℂ := fun i => w (s.symm i)
  let v := normalize u
  have pos : 0 < (u 0).im := ad.1 _
  have coord : v = pts (v 1).re (v 1).im (v 2).re (v 2).im (v 3).re (v 3).im :=
    normalize_pts pos
  refine ⟨s, hs, va, vr, ?_⟩
  refine TwistedCubicIdeal300.ordinate_constraint (v 1).re (v 2).re (v 3).re
    (v 1).im (v 2).im (v 3).im ?_ ?_
  · rwa [← coord]
  · rwa [← coord]

theorem no_rational_strip {w : Fin 4 → ℂ} {p : Pattern}
    (ad : Adm w) (vp : valid p) (rows : ∀ i, i ≠ 3 → Row w i (p i))
    (rat : RationalOrdinates w) : False :=
  TwistedCubicIdealStrip.no_rational_strip TwistedCubicIdeal100.no_admissible
    TwistedCubicIdeal103.no_admissible TwistedCubicIdeal123.no_admissible
    TwistedCubicIdeal133.no_admissible TwistedCubicIdeal300.no_admissible ad vp rows rat

#print axioms no_rational_strip
#print axioms real_residual

end OMA.SemiMagicCubes.TwistedCubicIdealClosure
