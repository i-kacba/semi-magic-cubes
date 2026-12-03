import TwistedCubicIdealNormalize

/-! The five ideal certificates, assembled after real affine normalization
and row relabeling. A rational ratio of ordinates is needed in pattern 300. -/
namespace OMA.SemiMagicCubes.TwistedCubicIdealStrip

open TwistedCubicProp3 TwistedCubicStripSymmetry TwistedCubicStripAllToFourth
open TwistedCubicIdealNormalize

def RationalOrdinates (w : Fin 4 → ℂ) : Prop :=
  ∀ i j, ∃ q : ℚ, (w i).im = (q : ℝ) * (w j).im

def Excludes (i j k : Fin 4) : Prop :=
  ∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ, Adm (pts x₁ y₁ x₂ y₂ x₃ y₃) →
    Sys (pts x₁ y₁ x₂ y₂ x₃ y₃) i j k → False

def ExcludesRational300 : Prop :=
  ∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ, Adm (pts x₁ y₁ x₂ y₂ x₃ y₃) →
    ∀ q : ℚ, y₃ = (q : ℝ) → Sys (pts x₁ y₁ x₂ y₂ x₃ y₃) 3 0 0 → False

/-- In the real strip every orbit except 300 is excluded after normalization. -/
theorem remaining_pattern {w : Fin 4 → ℂ} {p : Pattern}
    (p100 : Excludes 1 0 0) (p103 : Excludes 1 0 3)
    (p123 : Excludes 1 2 3) (p133 : Excludes 1 3 3)
    (ad : Adm w) (vp : valid p) (rows : ∀ i, i ≠ 3 → Row w i (p i)) :
    ∃ s : Equiv.Perm (Fin 4), s 3 = 3 ∧
      let v := normalize (fun i => w (s.symm i))
      Adm v ∧ Sys v 3 0 0 := by
  obtain ⟨s, hs, q, eq⟩ := seven_orbits p vp
  let u : Fin 4 → ℂ := fun i => w (s.symm i)
  have ua : Adm u := ⟨fun i => ad.1 (s.symm i), ad.2.comp s.symm.injective⟩
  let v := normalize u
  have va : Adm v := normalize_adm ua
  have vr (i : Fin 4) (hi : i ≠ 3) : Row v i (representative q i) := by
    have inv : s.symm i ≠ 3 := by
      intro e
      apply hi
      rw [← hs, ← e, Equiv.apply_symm_apply]
    have step := row_relabel w s (Ne.symm (vp.2 _ inv)) (rows _ inv)
    have step' : Row u i (representative q i) := by
      simpa only [Equiv.apply_symm_apply, show s (p (s.symm i)) = representative q i from eq i]
        using step
    exact normalize_row step'
  have coord : v = pts (v 1).re (v 1).im (v 2).re (v 2).im (v 3).re (v 3).im :=
    normalize_pts (ua.1 0)
  let chart := pts (v 1).re (v 1).im (v 2).re (v 2).im (v 3).re (v 3).im
  have normalizedAd : Adm chart := by
    change Adm (pts _ _ _ _ _ _)
    rwa [← coord]
  have trip : Sys v (representative q 0) (representative q 1) (representative q 2) :=
    ⟨vr 0 (by decide), vr 1 (by decide), vr 2 (by decide)⟩
  have trip' : Sys chart (representative q 0) (representative q 1) (representative q 2) := by
    change Sys (pts _ _ _ _ _ _) _ _ _
    rwa [← coord]
  fin_cases q
  · exact (p100 _ _ _ _ _ _ normalizedAd trip').elim
  · exact (no_cycle_120 va trip).elim
  · exact (p103 _ _ _ _ _ _ normalizedAd trip').elim
  · exact ⟨s, hs, va, trip⟩
  · exact (p123 _ _ _ _ _ _ normalizedAd trip').elim
  · exact (p133 _ _ _ _ _ _ normalizedAd trip').elim
  · exact (no_all_choose_fourth va trip).elim

theorem no_rational_strip {w : Fin 4 → ℂ} {p : Pattern}
    (p100 : Excludes 1 0 0) (p103 : Excludes 1 0 3)
    (p123 : Excludes 1 2 3) (p133 : Excludes 1 3 3) (p300 : ExcludesRational300)
    (ad : Adm w) (vp : valid p) (rows : ∀ i, i ≠ 3 → Row w i (p i))
    (rat : RationalOrdinates w) : False := by
  obtain ⟨s, _, va, vr⟩ := remaining_pattern p100 p103 p123 p133 ad vp rows
  let u : Fin 4 → ℂ := fun i => w (s.symm i)
  let v := normalize u
  have pos : 0 < (u 0).im := ad.1 _
  obtain ⟨q, hq⟩ := rat (s.symm 3) (s.symm 0)
  have ordinate : (v 3).im = (q : ℝ) := normalize_rational_ordinate pos 3 q hq
  have coord : v = pts (v 1).re (v 1).im (v 2).re (v 2).im (v 3).re (v 3).im :=
    normalize_pts pos
  refine p300 (v 1).re (v 2).re (v 3).re (v 1).im (v 2).im (v 3).im ?_ q ordinate ?_
  · rwa [← coord]
  · rwa [← coord]

/-- The imaginary components of elements of one imaginary quadratic field
have rational ratios. The common nonzero factor can be `sqrt 3`. -/
theorem rational_ordinates_of_common_factor {w : Fin 4 → ℂ}
    (ad : Adm w) (a : Fin 4 → ℚ) (b : ℝ)
    (h : ∀ i, (w i).im = (a i : ℝ) * b) : RationalOrdinates w := by
  intro i j
  have aj : a j ≠ 0 := by
    intro e
    have zj := ad.1 j
    rw [h j, e, Rat.cast_zero, zero_mul] at zj
    exact lt_irrefl _ zj
  have ar : (a j : ℝ) ≠ 0 := by exact_mod_cast aj
  refine ⟨a i / a j, ?_⟩
  rw [h i, h j, Rat.cast_div]
  field_simp

#print axioms remaining_pattern
#print axioms no_rational_strip
#print axioms rational_ordinates_of_common_factor

end OMA.SemiMagicCubes.TwistedCubicIdealStrip
