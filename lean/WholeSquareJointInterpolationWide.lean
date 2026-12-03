import WholeSquareJointInterpolation

/-! A real additive cube grid with a fixed small northwest rectangle and
two separating last gaps. Both weighted tests remain compatible even
with the largest product of two possible corner-strip contents. -/
namespace OMA.SemiMagicCubes.WholeSquareJointInterpolation

open ResearchClaims RootDeterminantUpper WholeSquareDetRatio

private def rowNodes (t : ℝ) : Fin 3 → ℝ := ![1,8,t^3]
private def colNodes (t : ℝ) : Fin 3 → ℝ := ![0,26,8*t^3]

def wideValue (t : ℝ) (i j : Fin 3) : ℝ := rowNodes t i+colNodes t j
noncomputable def wideGrid (t : ℝ) : Grid ℝ := fun i j => Φ 0 (wideValue t i j)

private def rank : Grid (Fin 9) := ![![0,2,6],![1,3,7],![4,5,8]]

private theorem rank_order : rank.Injective2 ∧ (∀ i, StrictMono (rank i)) ∧
    (∀ j, StrictMono (fun i => rank i j)) := by
  unfold Function.Injective2 StrictMono
  decide +kernel

private def increasingValues (t : ℝ) : Fin 9 → ℝ :=
  ![1,8,27,34,t^3,t^3+26,8*t^3+1,8*t^3+8,9*t^3]

private theorem wide_values {t : ℝ} (ht : 4≤t) : StrictMono (increasingValues t) := by
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) ht 3
  norm_num at c
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change (1:ℝ)<8; norm_num
  · change (8:ℝ)<27; norm_num
  · change (27:ℝ)<34; norm_num
  · change 34<t^3; linarith only [c]
  · change t^3<t^3+26; linarith
  · change t^3+26<8*t^3+1; linarith only [c]
  · change 8*t^3+1<8*t^3+8; linarith
  · change 8*t^3+8<9*t^3; linarith only [c]

private theorem at_rank (t : ℝ) (i j : Fin 3) :
    wideValue t i j=increasingValues t (rank i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [wideValue,rowNodes,colNodes,increasingValues,rank] <;> ring

private theorem order_wide {t : ℝ} (ht : 4≤t) :
    SortedRootGrid (wideGrid t) ∧ ∀ i j, (wideGrid t i j)^3=wideValue t i j := by
  have inc := wide_values ht
  have ip (k : Fin 9) : 0 < increasingValues t k :=
    (show (0:ℝ) < increasingValues t 0 by change (0:ℝ) < 1; norm_num).trans_le
      (inc.monotone (Fin.zero_le k))
  have pos (i j : Fin 3) : 0<wideValue t i j := by rw [at_rank]; exact ip _
  have root (i j : Fin 3) : (wideGrid t i j)^3=wideValue t i j := root_cube (pos i j)
  have st : StrictMono (fun k : Fin 9 => Φ 0 (increasingValues t k)) :=
    fun i j ij => root_strict (ip i) (inc ij)
  have eq (i j : Fin 3) : wideGrid t i j=Φ 0 (increasingValues t (rank i j)) := by
    unfold wideGrid
    rw [at_rank]
  refine ⟨⟨?_,fun i j => root_pos (pos i j),?_,?_,?_⟩,root⟩
  · intro i k j l e
    apply rank_order.1
    apply st.injective
    simpa only [← eq] using e
  · intro i j k jk
    rw [eq,eq]
    exact st (rank_order.2.1 i jk)
  · intro j i k ik
    change wideGrid t i j < wideGrid t k j
    rw [eq,eq]
    exact st (rank_order.2.2 j ik)
  · intro i j
    rw [root i j,root 0 0,root i 0,root 0 j]
    unfold wideValue
    ring

/-- In the wide two-tail regime, even replacing the squared strip
product in the weighted cutoff by the full squared height leaves slack.
All nine cubes close over the reals. -/
theorem wide_cutoff_slack {t : ℝ} (ht : 100≤t) :
    let g := wideGrid t
    SortedRootGrid g ∧ g 0 0=1 ∧ g 0 1=3 ∧ g 1 0=2 ∧ g 2 0=t ∧
    max (g 1 0^2*g 2 0^6*g 0 1^7) (g 0 1^2*g 0 2^6*g 1 0^7)*(g 2 2)^2 ≤
      5*axisSpan g*axisSpan (SixGaps.transpose g) := by
  let g := wideGrid t
  have t4 : 4≤t := by linarith only [ht]
  obtain ⟨hg,cb⟩ := order_wide t4
  have tp : 0<t := by linarith only [ht]
  have cube : StrictMono (fun s : ℝ => s^3) := Odd.strictMono_pow (by decide : Odd 3)
  have ca : g 0 0=1 := cube.injective (by
    have a := cb 0 0
    change (g 0 0)^3=1+0 at a
    norm_num at a ⊢
    exact a)
  have cb₁ : g 0 1=3 := cube.injective (by
    have e := cb 0 1
    change (g 0 1)^3=1+26 at e
    norm_num at e ⊢
    exact e)
  have cc₁ : g 1 0=2 := cube.injective (by
    have e := cb 1 0
    change (g 1 0)^3=8+0 at e
    norm_num at e ⊢
    exact e)
  have cc₂ : g 2 0=t := cube.injective (by
    have e := cb 2 0
    change (g 2 0)^3=t^3+0 at e
    simpa only [add_zero] using e)
  have t3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) t4 3
  norm_num at t3
  have bcap : g 0 2≤3*t := cube.le_iff_le.mp (by
    have e := cb 0 2
    change (g 0 2)^3=1+8*t^3 at e
    nlinarith only [e,t3])
  have zcap : g 2 2≤3*t := cube.le_iff_le.mp (by
    have e := cb 2 2
    change (g 2 2)^3=t^3+8*t^3 at e
    nlinarith only [e,t3])
  have xH : t^6≤axisSpan g := by
    have e : axisSpan g=26*(8*t^3)*(8*t^3-26) := by
      unfold axisSpan
      rw [cb 0 0,cb 0 1,cb 0 2]
      simp [wideValue,rowNodes,colNodes]
      <;> ring
    rw [e]
    have h := mul_le_mul (show t^3≤8*t^3 by linarith only [t3])
      (show t^3≤8*t^3-26 by linarith only [t3]) (pow_nonneg tp.le 3)
      (show 0≤8*t^3 by positivity)
    nlinarith only [h,pow_nonneg tp.le 6]
  have xV : t^6≤axisSpan (SixGaps.transpose g) := by
    have e : axisSpan (SixGaps.transpose g)=7*(t^3-1)*(t^3-8) := by
      unfold axisSpan SixGaps.transpose
      rw [cb 0 0,cb 1 0,cb 2 0]
      change (8+0-(1+0))*(t^3+0-(1+0))*(t^3+0-(8+0))=_
      ring
    rw [e]
    have h := mul_le_mul (show t^3/2≤t^3-1 by linarith only [t3])
      (show t^3/2≤t^3-8 by linarith only [t3]) (by positivity)
      (show 0≤t^3-1 by linarith only [t3])
    nlinarith only [h,pow_nonneg tp.le 6]
  have w₁ : g 1 0^2*g 2 0^6*g 0 1^7≤1000000*t^6 := by
    rw [cc₁,cc₂,cb₁]
    nlinarith only [pow_nonneg tp.le 6]
  have w₂ : g 0 1^2*g 0 2^6*g 1 0^7≤1000000*t^6 := by
    rw [cc₁,cb₁]
    have e := pow_le_pow_left₀ (hg.2.1 0 2).le bcap 6
    nlinarith only [e,pow_nonneg tp.le 6]
  have z := mul_le_mul (max_le w₁ w₂)
    (pow_le_pow_left₀ (hg.2.1 2 2).le zcap 2) (sq_nonneg _) (by positivity)
  have t12 := mul_le_mul xH xV (pow_nonneg tp.le 6)
    ((pow_nonneg tp.le 6).trans xH)
  have big := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) ht 4) (pow_nonneg tp.le 8)
  refine ⟨hg,ca,cb₁,cc₁,cc₂,?_⟩
  nlinarith only [z,t12,big,pow_nonneg tp.le 8]

#print axioms wide_cutoff_slack

end OMA.SemiMagicCubes.WholeSquareJointInterpolation
