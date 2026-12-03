import WholeSquareSecantClosure

/-! Positive primitive tables satisfying the two exact diagonal cube
relations while both outer normalized secant determinants grow. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantClosure

open ResearchClaims PrimitiveRoots WholeSquareRootStepProduct
open WholeSquareMixedDistortion WholeSquareCoupledSecants
open WholeSquareArchimedeanCap (Steps cross)

def diagonalTable (n : ℤ) : Grid ℤ :=
  ![![n,9*n,108*n-3],![10*n,12*n,108*n],![120*n-2,120*n,144*n]]

theorem table_diagonal_cubes (n : ℤ) :
    moment (diagonalTable n) 3 0 0=0 ∧ moment (diagonalTable n) 3 1 1=0 := by
  constructor
  · change (9*n)^3+(10*n)^3-n^3-(12*n)^3=0
    ring
  · change (108*n)^3+(120*n)^3-(12*n)^3-(144*n)^3=0
    ring

theorem table_primitive (n : ℤ) : Primitive (diagonalTable n) := by
  intro p hp h
  have three : (p:ℤ) ∣ 3 := by
    have a : (p:ℤ) ∣ n := h 0 0
    have b : (p:ℤ) ∣ 108*n-3 := h 0 2
    have eq : 108*n-(108*n-3)=(3:ℤ) := by ring
    exact eq ▸ dvd_sub (a.mul_left 108) b
  have two : (p:ℤ) ∣ 2 := by
    have a : (p:ℤ) ∣ n := h 0 0
    have b : (p:ℤ) ∣ 120*n-2 := h 2 0
    have eq : 120*n-(120*n-2)=(2:ℤ) := by ring
    exact eq ▸ dvd_sub (a.mul_left 120) b
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    (by simpa using dvd_sub three two)

theorem table_order {n : ℤ} (hn : 120≤n) :
    (diagonalTable n).Injective2 ∧ (∀ i j, 0<diagonalTable n i j) ∧
    (∀ i, StrictMono (diagonalTable n i)) ∧
    (∀ j, StrictMono (fun i => diagonalTable n i j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k l h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [diagonalTable] at h <;> norm_num <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonalTable] <;> omega
  · intro i j k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num at h <;> norm_num [diagonalTable] <;> omega
  · intro j i k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num at h <;> norm_num [diagonalTable] <;> omega

theorem table_common_steps (t : ℤ) :
    RowSteps (diagonalTable (36*t+1)) 2 ∧ ColSteps (diagonalTable (36*t+1)) 3 := by
  constructor
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [diagonalTable] <;> omega
  · intro j i k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [diagonalTable] <;> omega

theorem table_scale_limits (n : ℤ) :
    (∀ d, RowSteps (diagonalTable n) d → d∣2) ∧
    (∀ e, ColSteps (diagonalTable n) e → e∣3) := by
  constructor
  · intro d h
    have v := h 2 0 1
    change d ∣ 120*n-(120*n-2) at v
    simpa using v
  · intro e h
    have v := h 2 0 1
    change e ∣ 108*n-(108*n-3) at v
    simpa using v

theorem table_outer_areas (n : ℤ) :
    rowArea (diagonalTable n) 0 2=192*n^2-198*n+6 ∧
    colArea (diagonalTable n) 0 2=324*n^2-330*n+6 := by
  constructor <;> simp [colArea,rowArea,WholeSquareSecantArea.area,diagonalTable] <;> ring

theorem table_missing_cube {n : ℤ} (hn : 120≤n) :
    0 < moment (diagonalTable n) 3 0 1 := by
  change 0<(108*n-3)^3+(12*n)^3-(9*n)^3-(108*n)^3
  have h := mul_le_mul_of_nonneg_right hn (sq_nonneg n)
  nlinarith only [h,hn,sq_nonneg n]

/-- Even with a reconstructed positive integral anchor, neither normalized
outer determinant has a universal cap from the two diagonal equations. -/
theorem table_unbounded (M : ℤ) :
    ∃ t : ℤ, let n := 36*t+1
      120≤n ∧ 4*M<rowArea (diagonalTable n) 0 2 ∧
        9*M<colArea (diagonalTable n) 0 2 := by
  let t := max (M+1) 4
  let n := 36*t+1
  have hp : 4≤t := le_max_right _ _
  have ml : M+1≤t := le_max_left _ _
  have hn : 120≤n := by dsimp [n]; omega
  have nm : M<n := by dsimp [n]; omega
  obtain ⟨h,v⟩ := table_outer_areas n
  refine ⟨t,hn,?_,?_⟩
  · rw [h]
    have pr := mul_le_mul_of_nonneg_right (show 4≤192*n-198 by omega) (show 0≤n by omega)
    nlinarith only [pr,nm]
  · rw [v]
    have pr := mul_le_mul_of_nonneg_right (show 9≤324*n-330 by omega) (show 0≤n by omega)
    nlinarith only [pr,nm]

theorem table_normalized_unbounded (M : ℤ) :
    ∃ (g : Grid ℤ) (u v x y : Fin 3 → ℤ),
      Primitive g ∧ (∀ i j, 0<g i j) ∧ g.Injective2 ∧
      (∀ i, StrictMono (g i)) ∧ (∀ j, StrictMono (fun i => g i j)) ∧
      Steps g 2 u v ∧ Steps (fun r s => g s r) 3 x y ∧
      moment g 3 0 0=0 ∧ moment g 3 1 1=0 ∧ 0 < moment g 3 0 1 ∧
      M<cross u v 0 2 ∧ M<cross x y 0 2 := by
  obtain ⟨t,hn,hm,vm⟩ := table_unbounded M
  let n := 36*t+1
  let g := diagonalTable n
  let u : Fin 3 → ℤ := ![4*n,n,1]
  let v : Fin 3 → ℤ := ![1782*t+48,48*n,12*n]
  let x : Fin 3 → ℤ := ![3*n,n,1]
  let y : Fin 3 → ℤ := ![1320*t+36,36*n,12*n]
  have hr : Steps g 2 u v := by
    intro i
    fin_cases i <;> constructor <;> simp [g,diagonalTable,n,u,v] <;> ring
  have hc : Steps (fun r s => g s r) 3 x y := by
    intro j
    fin_cases j <;> constructor <;> simp [g,diagonalTable,n,x,y] <;> ring
  obtain ⟨inj,pos,row,col⟩ := table_order hn
  obtain ⟨nw,se⟩ := table_diagonal_cubes n
  refine ⟨g,u,v,x,y,table_primitive n,pos,inj,row,col,hr,hc,nw,se,table_missing_cube hn,?_,?_⟩
  · have eq := area_step_scale hr 0 2
    change 4*M<rowArea g 0 2 at hm
    rw [eq] at hm
    nlinarith only [hm]
  · have eq := area_step_scale hc 0 2
    change 9*M<colArea g 0 2 at vm
    rw [colArea,eq] at vm
    nlinarith only [vm]

#print axioms table_diagonal_cubes
#print axioms table_order
#print axioms table_primitive
#print axioms table_common_steps
#print axioms table_scale_limits
#print axioms table_outer_areas
#print axioms table_missing_cube
#print axioms table_unbounded
#print axioms table_normalized_unbounded

end OMA.SemiMagicCubes.WholeSquareSecantClosure
