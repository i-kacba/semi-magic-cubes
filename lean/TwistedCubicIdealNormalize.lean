import TwistedCubicStripAllToFourth

/-! The affine change from the ordinary strip to the normalized chart
used by the ideal certificates. -/
namespace OMA.SemiMagicCubes.TwistedCubicIdealNormalize

open TwistedCubicProp3 TwistedCubicStripSymmetry TwistedCubicStripAllToFourth
open ComplexConjugate

def affine (r s : ℝ) (z : ℂ) : ℂ := (r:ℂ)*z+(s:ℂ)

theorem affine_row (r s : ℝ) (a b c d : ℂ) :
    rowE (affine r s a) (affine r s b) (affine r s c) (affine r s d) =
      (r:ℂ)^3 * rowE a b c d := by
  simp [rowE, affine, map_mul, map_add]
  ring

noncomputable def normalize (w : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun i => affine (1/(w 0).im) (-(w 0).re/(w 0).im) (w i)

theorem normalize_zero (w : Fin 4 → ℂ) (h : 0<(w 0).im) :
    normalize w 0=Complex.I := by
  apply Complex.ext
  · simp [normalize,affine,Complex.mul_re,Complex.add_re]
    field_simp [h.ne']
    ring
  · simp [normalize,affine,Complex.mul_im,Complex.add_im,h.ne']

theorem normalize_adm {w : Fin 4 → ℂ} (ad : Adm w) : Adm (normalize w) := by
  have p := ad.1 0
  have n : ((1/(w 0).im:ℝ):ℂ)≠0 := by exact_mod_cast (one_div_ne_zero p.ne')
  refine ⟨?_,?_⟩
  · intro j
    simp [normalize,affine,Complex.mul_im,Complex.add_im]
    exact mul_pos (inv_pos.mpr p) (ad.1 j)
  · intro i j h
    apply ad.2
    exact mul_left_cancel₀ n (add_right_cancel h)

theorem normalize_row {w : Fin 4 → ℂ} {i j : Fin 4} (eq : Row w i j) :
    Row (normalize w) i j := by
  unfold Row normalize at *
  rw [affine_row,eq,mul_zero]

/-- Ratios of imaginary parts remain rational when an arbitrary nonzero
owned ordinate is normalized to one. -/
theorem normalize_rational_ordinate {w : Fin 4 → ℂ} (p : 0<(w 0).im)
    (j : Fin 4) (q : ℚ) (hq : (w j).im=(q:ℝ)*(w 0).im) :
    (normalize w j).im=(q:ℝ) := by
  simp [normalize,affine,Complex.mul_im,Complex.add_im,hq]
  field_simp [p.ne']

theorem normalize_pts {w : Fin 4 → ℂ} (p : 0<(w 0).im) :
    normalize w=pts (normalize w 1).re (normalize w 1).im
      (normalize w 2).re (normalize w 2).im (normalize w 3).re (normalize w 3).im := by
  funext i
  fin_cases i
  · simpa [pts,Complex.I] using normalize_zero w p
  all_goals exact Complex.ext rfl rfl

#print axioms affine_row
#print axioms normalize_adm
#print axioms normalize_row
#print axioms normalize_rational_ordinate
#print axioms normalize_pts

end OMA.SemiMagicCubes.TwistedCubicIdealNormalize
