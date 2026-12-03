import WholeSquareQuarticNumeratorCenters
import WholeSquareDetRatio

/-! The real width of all six lines sharpens the reduced numerator bound. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticNumeratorWidth

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareLineContentHeight WholeSquareQuarticNumerator

private def span (g : Grid ℤ) (j : Fin 3) := g 2 j-g 0 j

private theorem span_pos {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) : 0<span g j :=
  sub_pos.mpr (hg.2.2.2.1 j (by decide : (0:Fin 3)<2))

private theorem axis_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    64*allRootSteps g ≤ ((∏ j, span g j))^3 := by
  let f (j : Fin 3) := (g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)
  have line (j : Fin 3) : 4*f j ≤ (span g j)^3 := by
    have h : 4*((g 1 j-g 0 j)*(g 2 j-g 1 j)) ≤ (span g j)^2 := by
      unfold span
      nlinarith only [sq_nonneg ((g 1 j-g 0 j)-(g 2 j-g 1 j))]
    have h' := mul_le_mul_of_nonneg_right h (span_pos hg j).le
    dsimp [f,span] at h' ⊢
    linarith only [h']
  have nonneg (j : Fin 3) : 0 ≤ 4*f j := by
    have a := (hg.2.2.2.1 j (by decide : (0:Fin 3)<1)).le
    have b := (hg.2.2.2.1 j (by decide : (1:Fin 3)<2)).le
    have c := (span_pos hg j).le
    dsimp [span] at c
    dsimp [f]
    exact mul_nonneg (by decide) (mul_nonneg (mul_nonneg (sub_nonneg.mpr a) c) (sub_nonneg.mpr b))
  calc
    _ = ∏ j, 4*f j := by simp only [allRootSteps,rootStepProduct,Fin.prod_univ_three,f]; ring
    _ ≤ ∏ j, (span g j)^3 := Finset.prod_le_prod (fun j _ => nonneg j) (fun j _ => line j)
    _ = _ := by simp only [Fin.prod_univ_three,mul_pow]

private theorem axes_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    16*((∏ j, span g j)*(∏ i, span (SixGaps.transpose g) i)) ≤ (g 2 2-g 0 0)^6 := by
  let v := span g
  let w := span (SixGaps.transpose g)
  let W := g 2 2-g 0 0
  have vp (j) : 0<v j := span_pos hg j
  have wp (i) : 0<w i := span_pos (AxialSearch.transpose_grid hg) i
  have ab : v 0+w 2=W := by dsimp [v,w,span,SixGaps.transpose,W]; ring
  have cd : v 2+w 0=W := by dsimp [v,w,span,SixGaps.transpose,W]; ring
  have midv : v 1≤W := by
    dsimp [v,span,W]
    linarith only [hg.2.2.1 2 (by decide : (1:Fin 3)<2),hg.2.2.1 0 (by decide : (0:Fin 3)<1)]
  have midw : w 1≤W := by
    dsimp [w,span,SixGaps.transpose,W]
    linarith only [hg.2.2.2.1 2 (by decide : (1:Fin 3)<2),hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)]
  have x : 4*v 0*w 2≤W^2 := by rw [←ab]; nlinarith only [sq_nonneg (v 0-w 2)]
  have y : 4*v 2*w 0≤W^2 := by rw [←cd]; nlinarith only [sq_nonneg (v 2-w 0)]
  have z : v 1*w 1≤W^2 := by simpa only [sq] using mul_le_mul midv midw (wp 1).le ((vp 1).le.trans midv)
  calc
    _ = (4*v 0*w 2)*(4*v 2*w 0)*(v 1*w 1) := by change 16*((∏ j,v j)*(∏ i,w i))=_; simp only [Fin.prod_univ_three]; ring
    _ ≤ (W^2*W^2)*W^2 := mul_le_mul (mul_le_mul x y (by have := vp 2; have := wp 0; positivity) (sq_nonneg _)) z
      (mul_nonneg (vp 1).le (wp 1).le) (by positivity)
    _ = _ := by change W^2*W^2*W^2=W^6; ring

theorem steps_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    4096^2*rootSteps g ≤ (g 2 2-g 0 0)^18 := by
  let t := SixGaps.transpose g
  let v := ∏ j, span g j
  let w := ∏ j, span t j
  have ht : SortedRootGrid t := AxialSearch.transpose_grid hg
  have vp : 0<v := Finset.prod_pos fun j _ => span_pos hg j
  have wp : 0<w := Finset.prod_pos fun j _ => span_pos ht j
  have a : 64*allRootSteps g≤v^3 := axis_bound hg
  have b : 64*allRootSteps t≤w^3 := axis_bound ht
  have ap : 0 < allRootSteps t := by
    have pos (i k : Fin 3) (lt : i<k) : 0<rootStepProduct t i k :=
      Finset.prod_pos fun j _ => sub_pos.mpr (ht.2.2.2.1 j lt)
    exact mul_pos (mul_pos (pos 0 1 (by decide)) (pos 0 2 (by decide))) (pos 1 2 (by decide))
  have h := mul_le_mul a b (mul_nonneg (by decide : (0:ℤ)≤64) ap.le) (pow_nonneg vp.le 3)
  have q : 16*(v*w) ≤ (g 2 2-g 0 0)^6 := axes_bound hg
  calc
    _ = 4096*((64*allRootSteps g)*(64*allRootSteps t)) := by dsimp [rootSteps,t]; ring
    _ ≤ 4096*(v^3*w^3) := mul_le_mul_of_nonneg_left h (by decide)
    _ = (16*(v*w))^3 := by ring
    _ ≤ ((g 2 2-g 0 0)^6)^3 := pow_le_pow_left₀ (by positivity) q 3
    _ = _ := by ring

private theorem det_upper {g : Grid ℤ} (hg : SortedRootGrid g) :
    5*(Matrix.of g).det < 9*g 2 2*minor g := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i k j l e
      apply hg.1
      change (g i j : ℝ) = g k l at e
      exact_mod_cast e
    · intro i j; dsimp [f]; exact_mod_cast hg.2.1 i j
    · intro i j k h; dsimp [f]; exact_mod_cast hg.2.2.1 i h
    · intro j i k h; dsimp [f]; exact_mod_cast hg.2.2.2.1 j h
    · intro i j; dsimp [f]; exact_mod_cast hg.2.2.2.2 i j
  have hi := (WholeSquareDetRatio.grid_ratio_bounds hf).2
  simp only [Matrix.det_fin_three,Matrix.of_apply,f,minor,m] at hi ⊢
  exact_mod_cast hi

theorem determinants_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    27*g 0 0^16*g 2 2^3*(minor g*(Matrix.of g).det) <
      SixGaps.gapProduct g*(g 2 2-g 0 0)^6 := by
  let K := minor g
  let D := (Matrix.of g).det
  let Δ := SixGaps.gapProduct g
  let Z := g 2 2
  let W := Z-g 0 0
  have zp : 0<Z := hg.2.1 2 2
  have dp : 0<D := RootDeterminant.det_pos_int hg
  have gp : 0<Δ := ResidualGapProduct.gapProduct_pos hg
  have a : 5*D*Z^3<9*W^6 := calc
    _ < (9*Z*K)*Z^3 := mul_lt_mul_of_pos_right (det_upper hg) (pow_pos zp 3)
    _ = 9*(K*Z^4) := by ring
    _ < _ := mul_lt_mul_of_pos_left (WholeSquareAffineMinorResidual.minor_width hg) (by decide : (0:ℤ)<9)
  have b := mul_lt_mul_of_pos_right (magnitude_int hg).1 (mul_pos dp (pow_pos zp 3))
  change 243*g 0 0^16*K*(D*Z^3)<5*Δ*(D*Z^3) at b
  change 27*g 0 0^16*Z^3*(K*D)<Δ*W^6
  linarith only [b,mul_lt_mul_of_pos_left a gp]

theorem numerator_width {g : Grid ℤ} (hg : SortedRootGrid g) {b : ℤ} (bp : 0<b) :
    (110592*g 0 0^16*g 2 2^3)^2 < b*numerator g b*(g 2 2-g 0 0)^30 := by
  let k := minor g*(Matrix.of g).det
  let W := g 2 2-g 0 0
  let Δ := SixGaps.gapProduct g
  let A := 27*g 0 0^16*g 2 2^3
  have ap : 0<A := by dsimp [A]; have := hg.2.1 0 0; have := hg.2.1 2 2; positivity
  have kp : 0<k := mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)
  have jp := WholeSquareRamifiedCofactor.steps_pos hg
  have gp : 0<Δ := ResidualGapProduct.gapProduct_pos hg
  have wp : 0<weight g := mul_pos (pow_pos kp 2) jp
  have h : A*k<Δ*W^6 := determinants_width hg
  have h2 := pow_lt_pow_left₀ h (mul_pos ap kp).le (by decide : 2≠0)
  have s : 4096^2*rootSteps g≤W^18 := steps_width hg
  let T := 110592*g 0 0^16*g 2 2^3
  have key : T^2*weight g < Δ^2*W^30 := calc
    _ = (A*k)^2*(4096^2*rootSteps g) := by unfold weight; dsimp only [T,A,k]; ring
    _ < (Δ*W^6)^2*(4096^2*rootSteps g) := mul_lt_mul_of_pos_right h2 (by positivity)
    _ ≤ (Δ*W^6)^2*W^18 := mul_le_mul_of_nonneg_left s (sq_nonneg _)
    _ = _ := by ring
  let d : ℤ := Int.gcd (Δ^2) (b*weight g)
  have eqn : numerator g b*d=Δ^2 := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have np : 0<numerator g b := pos_of_mul_pos_left (eqn.symm ▸ pow_pos gp 2) (by dsimp [d]; positivity)
  have le : d≤b*weight g := Int.le_of_dvd (mul_pos bp wp) (Int.gcd_dvd_right _ _)
  apply lt_of_mul_lt_mul_right (a:=weight g) _ wp.le
  calc
    _ < Δ^2*W^30 := key
    _ = numerator g b*d*W^30 := by rw [eqn]
    _ ≤ numerator g b*(b*weight g)*W^30 := by gcongr
    _ = _ := by ring

#print axioms steps_width
#print axioms determinants_width
#print axioms numerator_width

end OMA.SemiMagicCubes.WholeSquareQuarticNumeratorWidth
