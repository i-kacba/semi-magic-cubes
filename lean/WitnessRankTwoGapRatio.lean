import WitnessRankTwoGap

/-! A second projection, normalizing the shared root to one before taking secants. -/

namespace OMA.WitnessRankTwoGap

open OMA.WitnessRankTwo (Point total curveSum pivot)

def ratioWeights : Point := (curveSum false,curveSum true)
def scaleCube (p : Point) : ℚ := gap / value (1,1) p

/-- Restore the two section equations from a ratio point and a common cube scale. -/
theorem scale_reduction {x y e : ℚ} (he : e ≠ 0) :
    (e^3+(e*x)^3=curveSum true ∧ e^3+(e*y)^3=curveSum false) ↔
      (value ratioWeights (x,y)=gap ∧ e^3*value (1,1) (x,y)=gap) := by
  have hAB : curveSum true - curveSum false = gap := by norm_num [curveSum,pivot,total,gap]
  have hg : gap ≠ 0 := by norm_num [gap]
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 3 he)
      change e^3*(curveSum false*x^3-curveSum true*y^3)=e^3*gap
      rw [← hAB]
      linear_combination curveSum false * hl - curveSum true * hr
    · change e^3*(1*x^3-1*y^3)=gap
      simp only [one_mul]
      rw [← hAB]
      linear_combination hl-hr
  · rintro ⟨hw,hs⟩
    change curveSum false*x^3-curveSum true*y^3=gap at hw
    change e^3*(1*x^3-1*y^3)=gap at hs
    simp only [one_mul] at hs
    constructor
    · apply mul_left_cancel₀ hg
      rw [← hAB] at hw hs ⊢
      linear_combination curveSum true * hs - e^3 * hw
    · apply mul_left_cancel₀ hg
      rw [← hAB] at hw hs ⊢
      linear_combination curveSum false * hs - e^3 * hw

theorem ratio_difference_pos {p : Point} (hp : positive p) (h : value ratioWeights p = gap) :
    0 < value (1,1) p := by
  have hy : 0 < p.2^3 := pow_pos hp.2 _
  norm_num [value,ratioWeights,curveSum,pivot,total,gap] at h ⊢
  linarith

def ratioSeeds : List Point := [(178/675,165/675),(115/678,72/678)]
def ratioRoundOne : List Point := advance ratioWeights ratioSeeds
def ratioRoundTwo : List Point := advance ratioWeights ratioRoundOne
def ratioRoundThree : List Point := advance ratioWeights ratioRoundTwo

theorem ratio_seeds_valid : ∀ p ∈ ratioSeeds, value ratioWeights p=gap := by
  have h : ratioSeeds.all (fun p => decide (value ratioWeights p=gap)) = true := by decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem ratio_roundThree_valid : ∀ p ∈ ratioRoundThree, value ratioWeights p=gap :=
  advance_preserves (advance_preserves (advance_preserves ratio_seeds_valid))

theorem marked_scales : scaleCube (178/675,165/675)=(675:ℚ)^3 ∧
    scaleCube (115/678,72/678)=(678:ℚ)^3 := by
  norm_num [scaleCube,gap,value]

def ratioCheck (p : Point) : Bool :=
  if positive p then
    p == (178/675,165/675) || p == (115/678,72/678) || !cubeRat (scaleCube p)
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ratio_check_ok : ratioRoundThree.all ratioCheck = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem ratio_counts : ratioRoundOne.length=5 ∧ ratioRoundTwo.length=12 ∧ ratioRoundThree.length=35 ∧
    (ratioRoundThree.filter (fun p => decide (positive p))).length=10 := by decide +kernel

theorem only_marked_scales {p : Point} (hp : p ∈ ratioRoundThree) (hpos : positive p)
    {e : ℚ} (hscale : e^3=scaleCube p) : e=675 ∨ e=678 := by
  have h := List.all_eq_true.mp ratio_check_ok p hp
  rw [ratioCheck, if_pos hpos] at h
  have he : p=(178/675,165/675) ∨ p=(115/678,72/678) := by simpa [← hscale,cubeRat_pow] using h
  have hinj := (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective
  rcases he with rfl | rfl
  · exact Or.inl (hinj (hscale.trans marked_scales.1))
  · exact Or.inr (hinj (hscale.trans marked_scales.2))

theorem no_complete_ratioRoundThree {x y e z : ℚ} (hp : (x,y) ∈ ratioRoundThree)
    (hpos : positive (x,y)) (he : 0 < e) (hscale : e^3=scaleCube (x,y))
    (hz : z^3=total-(e*x)^3-72^3) (hne : e ≠ 678) : False := by
  have hg := ratio_roundThree_valid _ hp
  have hk : e^3*value (1,1) (x,y)=gap :=
    (eq_div_iff (ratio_difference_pos hpos hg).ne').mp hscale
  obtain ⟨h618,h619⟩ := (scale_reduction he.ne').mpr ⟨hg,hk⟩
  exact OMA.WitnessRankTwo.only_old_cube_completion
    (only_marked_scales hp hpos hscale) h618 h619 hz hne

end OMA.WitnessRankTwoGap

#print axioms OMA.WitnessRankTwoGap.scale_reduction
#print axioms OMA.WitnessRankTwoGap.ratio_difference_pos
#print axioms OMA.WitnessRankTwoGap.ratio_seeds_valid
#print axioms OMA.WitnessRankTwoGap.ratio_roundThree_valid
#print axioms OMA.WitnessRankTwoGap.marked_scales
#print axioms OMA.WitnessRankTwoGap.ratio_check_ok
#print axioms OMA.WitnessRankTwoGap.ratio_counts
#print axioms OMA.WitnessRankTwoGap.only_marked_scales
#print axioms OMA.WitnessRankTwoGap.no_complete_ratioRoundThree
