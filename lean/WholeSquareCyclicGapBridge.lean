import WholeSquareCyclicGrowth

/-! The nine transverse cube differences retain the product of all six gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclicGrowth

open ResearchClaims WholeSquareCanonicalPrimitive WholeSquareCanonicalFibres
open WholeSquareCanonicalCyclic (cycle trGrid)
open WholeSquareCubicSlopeDet (next prev next_zero next_one next_two prev_zero prev_one prev_two)
open WholeSquareFaceNormCofactor (vertical horizontal diag anti cof faceNorm cof_norm)

theorem face_cube_difference {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (diag g i j * g i j)^3 - (anti g i j * g i j)^3 =
      -(g i j)^3 * (vertical g i * horizontal g j) := by
  have v := cof_norm hg i j
  unfold cof faceNorm WholeSquareUncreditedGapNorm.quad at v
  linear_combination (g i j)^3 * v

private theorem product_vertical (g : Grid ℤ) :
    vertical g 0 * vertical g 1 * vertical g 2 = -(∏ i, SixGaps.gap g i) := by
  rw [Fin.prod_univ_three]
  change (g 2 0^3-g 1 0^3)*(g 0 0^3-g 2 0^3)*(g 1 0^3-g 0 0^3) =
    -((g 1 0^3-g 0 0^3)*(g 2 0^3-g 0 0^3)*(g 2 0^3-g 1 0^3))
  ring

theorem differences_identity {g : Grid ℤ} (hg : SortedRootGrid g) :
    differences (a g) (b g) (c g) (x g) (y g) (z g) =
      (a g*b g*c g)^3 * (SixGaps.gapProduct g)^3 := by
  let v := vertical g
  let h := horizontal g
  let f (i j : Fin 3) := (g i j)^3 * (v i*h j)
  have f22 : (x g)^3-(a g)^3 = f 2 2 := by
    have d := face_cube_difference hg 2 2
    simp only [diag,anti,next_two,prev_two] at d
    unfold f v h a x
    linear_combination -d
  have f00 : (y g)^3-(a g)^3 = f 0 0 := by
    have d := face_cube_difference hg 0 0
    simp only [diag,anti,next_zero,prev_zero] at d
    unfold f v h a y
    linear_combination -d
  have f11 : (z g)^3-(a g)^3 = f 1 1 := by
    have d := face_cube_difference hg 1 1
    simp only [diag,anti,next_one,prev_one] at d
    unfold f v h a z
    linear_combination -d
  have f10 : (b g)^3-(x g)^3 = -f 1 0 := by
    have d := face_cube_difference hg 1 0
    simp only [diag,anti,next_one,prev_one,next_zero,prev_zero] at d
    unfold f v h b x cycle
    linear_combination d
  have f21 : (b g)^3-(y g)^3 = -f 2 1 := by
    have d := face_cube_difference hg 2 1
    simp only [diag,anti,next_two,prev_two,next_one,prev_one] at d
    unfold f v h b y cycle
    linear_combination d
  have f02 : (z g)^3-(b g)^3 = f 0 2 := by
    have d := face_cube_difference hg 0 2
    simp only [diag,anti,next_zero,prev_zero,next_two,prev_two] at d
    unfold f v h z b cycle
    linear_combination -d
  have f01 : (c g)^3-(x g)^3 = -f 0 1 := by
    have d := face_cube_difference hg 0 1
    simp only [diag,anti,next_zero,prev_zero,next_one,prev_one] at d
    unfold f v h c x cycle trGrid
    linear_combination d
  have f12 : (c g)^3-(y g)^3 = -f 1 2 := by
    have d := face_cube_difference hg 1 2
    simp only [diag,anti,next_one,prev_one,next_two,prev_two] at d
    unfold f v h c y cycle trGrid
    linear_combination d
  have f20 : (z g)^3-(c g)^3 = f 2 0 := by
    have d := face_cube_difference hg 2 0
    simp only [diag,anti,next_two,prev_two,next_zero,prev_zero] at d
    unfold f v h z c cycle trGrid
    linear_combination -d
  have vh : (v 0*v 1*v 2)*(h 0*h 1*h 2) = SixGaps.gapProduct g := by
    change (vertical g 0*vertical g 1*vertical g 2)*
      (vertical (SixGaps.transpose g) 0*vertical (SixGaps.transpose g) 1*
        vertical (SixGaps.transpose g) 2) = _
    rw [product_vertical, product_vertical, neg_mul_neg, SixGaps.gapProduct]
  unfold differences
  rw [f22,f00,f11,f10,f21,f02,f01,f12,f20,←vh]
  dsimp only [f,a,b,c,cycle,trGrid]
  ring

private theorem differences_scale (G A B C X Y Z : ℤ) :
    differences (G^2*A) (G^2*B) (G^2*C) (G^2*X) (G^2*Y) (G^2*Z) =
      G^54 * differences A B C X Y Z := by
  have factor (w t : ℤ) : (G^2*w)^3-(G^2*t)^3=G^6*(w^3-t^3) := by ring
  unfold differences
  simp only [factor]
  generalize X^3-A^3 = d1, Y^3-A^3 = d2, Z^3-A^3 = d3, B^3-X^3 = d4,
    B^3-Y^3 = d5, Z^3-B^3 = d6, C^3-X^3 = d7, C^3-Y^3 = d8, Z^3-C^3 = d9
  ring

theorem normalized_cycle_bounds {g : Grid ℤ} (hg : SortedRootGrid g)
    {G A B C X Y Z' : ℤ} (gp : 0 < G)
    (ea : a g = G^2*A) (eb : b g = G^2*B) (ec : c g = G^2*C)
    (ex : x g = G^2*X) (ey : y g = G^2*Y) (ez : z g = G^2*Z') :
    3*(max B C)^2 < (min B C)^3 ∧
      (g 2 2)^80 < 256*G^72*(min B C)^51 := by
  have gg := sq_pos_of_pos gp
  have o := comparisons hg
  rw [ea,eb,ec,ex,ey,ez] at o
  have order : Comparisons A B C X Y Z' := by
    simpa only [Comparisons,mul_pos_iff_of_pos_left gg,mul_lt_mul_iff_right₀ gg] using o
  have cb := cube_balance hg
  rw [ea,eb,ec,ex,ey,ez] at cb
  have balance : A^3+B^3+C^3=X^3+Y^3+Z'^3 := by
    apply mul_left_cancel₀ (pow_pos gg 3).ne'
    linear_combination cb
  have comp := cycle_comparison order balance
  refine ⟨comp,?_⟩
  let m := min B C
  let n := max B C
  have ap := order.1
  have bp := (ap.trans order.2.1).trans order.2.2.2.1
  have cp := (ap.trans order.2.1).trans order.2.2.2.2.2.1
  have mp : 0 < m := lt_min bp cp
  have np : 0 < n := bp.trans_le (le_max_left _ _)
  have bc : B*C=m*n := by
    rcases le_total B C with le|le
    · simp [m,n,min_eq_left le,max_eq_right le]
    · simp [m,n,min_eq_right le,max_eq_left le,mul_comm]
  let Δ := SixGaps.gapProduct g
  have dp : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  have di := differences_identity hg
  rw [ea,eb,ec,ex,ey,ez,differences_scale] at di
  have common : G^54 * differences A B C X Y Z' = G^18*(A*B*C)^3*Δ^3 := by
    convert di using 1 <;> dsimp only [Δ] <;> ring
  have exact' : (A*B*C)^3*Δ^3 = G^36*differences A B C X Y Z' := by
    apply mul_left_cancel₀ (pow_pos gp 18).ne'
    linear_combination -common
  have cap := differences_bound order balance
  change differences A B C X Y Z' ≤ 16*m^15*n^12 at cap
  have mid : (m*n)^3*Δ^3 ≤ (m*n)^3*(16*G^36*m^12*n^9) := calc
    _ ≤ (A*B*C)^3*Δ^3 := by
      have one : 1 ≤ A := ap
      have mn : m*n ≤ A*B*C := by
        calc m*n = B*C := bc.symm
             _ = 1*(B*C) := (one_mul _).symm
             _ ≤ A*(B*C) := mul_le_mul_of_nonneg_right one (mul_pos bp cp).le
             _ = _ := by ring
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos mp np).le mn 3) (pow_pos dp 3).le
    _ = G^36*differences A B C X Y Z' := exact'
    _ ≤ G^36*(16*m^15*n^12) := mul_le_mul_of_nonneg_left cap (pow_pos gp 36).le
    _ = _ := by ring
  have six := (mul_le_mul_iff_right₀ (pow_pos (mul_pos mp np) 3)).mp mid
  have low := (WholeSquareTransversalSum.Height.height_fortieth hg).trans_le six
  have n2 : n^2 ≤ m^3 := by
    change 3*n^2 < m^3 at comp
    nlinarith only [comp,sq_nonneg n]
  have n18 : n^18 ≤ m^27 := by
    calc n^18 = (n^2)^9 := by ring
         _ ≤ (m^3)^9 := pow_le_pow_left₀ (sq_nonneg n) n2 9
         _ = m^27 := by ring
  calc
    (g 2 2)^80 = ((g 2 2)^40)^2 := by ring
    _ < (16*G^36*m^12*n^9)^2 :=
      pow_lt_pow_left₀ low (pow_pos (hg.2.1 2 2) 40).le (by decide)
    _ = (256*G^72*m^24)*n^18 := by ring
    _ ≤ (256*G^72*m^24)*m^27 :=
      mul_le_mul_of_nonneg_left n18 (by positivity)
    _ = 256*G^72*(min B C)^51 := by dsimp [m]; ring

#print axioms face_cube_difference
#print axioms differences_identity
#print axioms normalized_cycle_bounds
#print axioms WholeSquareTransversalSum.Height.height_fortieth

end OMA.SemiMagicCubes.WholeSquareCyclicGrowth
