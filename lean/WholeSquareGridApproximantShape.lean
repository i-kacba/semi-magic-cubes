import WholeSquareCubicMixedHeight
import WholeSquareCoupledSecants

/-! A geometric cutoff for the proposed thin-axis error regime. -/
namespace OMA.SemiMagicCubes.WholeSquareGridApproximant

open ResearchClaims WholeSquareMixedHeight WholeSquareCoupledSecants

/-- Making the product of the longitudinal root spread and the square of
the transverse spread linear in the height already bounds the entire grid. -/
theorem thin_axis_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (thin : ver g*(hor g)^2 ≤ C*g 2 2) :
    81*(g 2 2)^2 < 8*365^2*C^3 := by
  let Z := g 2 2
  let S := outer g
  let W := hor g
  let U := ver g
  have zp : 0 < Z := hg.2.1 2 2
  have wp : 0 < W := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have sp : 0 < S := (by decide : (0 : ℤ) < 24).trans_le (SpreadHeight.outer_mixed_at_least_24 hg)
  have sw : S < W := by
    unfold S W outer hor
    linarith only [hg.2.2.1 2 (show (0 : Fin 3) < 2 by decide)]
  have area := outer_mixed_upper hg
  change Z*S < 2*(W*U) at area
  have h : (S*W)*Z < (2*C)*Z := by
    calc
      _ = (Z*S)*W := by ring
      _ < (2*(W*U))*W := mul_lt_mul_of_pos_right area wp
      _ = 2*(U*W^2) := by ring
      _ ≤ _ := by linarith only [thin]
  have ss : S^2 < 2*C := by
    calc
      S^2 = S*S := pow_two _
      _ < S*W := mul_lt_mul_of_pos_left sw sp
      _ < 2*C := lt_of_mul_lt_mul_right h zp.le
  have top := pow_lt_pow_left₀ (WholeSquareCubicMixedHeight.height hg)
    (show 0 ≤ 9*Z by positivity) (by decide : 2 ≠ 0)
  have next := pow_lt_pow_left₀ ss (sq_nonneg _) (by decide : 3 ≠ 0)
  calc
    81*Z^2 = (9*Z)^2 := by ring
    _ < (365*S^3)^2 := top
    _ = 365^2*(S^2)^3 := by ring
    _ < 365^2*(2*C)^3 := mul_lt_mul_of_pos_left next (by decide)
    _ = _ := by ring

theorem shape_alternative {g : Grid ℤ} (hg : SortedRootGrid g) (C : ℤ) :
    81*(g 2 2)^2 < 8*365^2*C^3 ∨
      (C*g 2 2 < ver g*(hor g)^2 ∧ C*g 2 2 < hor g*(ver g)^2) := by
  by_cases root : 81*(g 2 2)^2 < 8*365^2*C^3
  · exact Or.inl root
  · apply Or.inr
    refine ⟨lt_of_not_ge (fun h => root (thin_axis_cutoff hg h)), ?_⟩
    apply lt_of_not_ge
    intro h
    exact root (thin_axis_cutoff (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg) h)

#print axioms thin_axis_cutoff
#print axioms shape_alternative

end OMA.SemiMagicCubes.WholeSquareGridApproximant
