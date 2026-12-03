import WholeSquareSecantClosure

/-! An eight-cube control for the two normalized outer secants.
Only one of the four independent anchored cube equations is missing. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantClosure

open ResearchClaims PrimitiveRoots WholeSquareRootStepProduct WholeSquareCoupledSecants

/-- Use the eight known roots of the fixed control, after sorting its
columns. The last row's middle entry is filled with an integer. -/
def eightTable (n : ℤ) : Grid ℤ :=
  ![![798*n,4424*n,7980*n],![7182*n,7700*n,9576*n],
    ![10431*n,10688*n+1,11799*n]]

theorem eight_primitive (n : ℤ) : Primitive (eightTable n) := by
  intro p hp h
  have lin : n = -13117*(798*n)+1009*(10431*n)-13*(4424*n) := by ring
  have ndiv : (p:ℤ) ∣ n := lin.symm ▸
    dvd_sub (dvd_add ((h 0 0).mul_left _) ((h 2 0).mul_left _)) ((h 0 1).mul_left _)
  have one : (p:ℤ) ∣ 1 := by
    have v : (p:ℤ) ∣ 10688*n+1 := h 2 1
    simpa using dvd_sub v (ndiv.mul_left 10688)
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one one

theorem eight_order {n : ℤ} (hn : 5≤n) :
    (eightTable n).Injective2 ∧ (∀ i j, 0<eightTable n i j) ∧
      (∀ i, StrictMono (eightTable n i)) ∧ (∀ j, StrictMono (fun i => eightTable n i j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k l h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [eightTable] at h <;> norm_num <;> omega
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [eightTable] <;> omega
  · intro i j k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num at h <;> norm_num [eightTable] <;> omega
  · intro j i k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num at h <;> norm_num [eightTable] <;> omega

theorem eight_cube_equations (n : ℤ) :
    let g := eightTable n
    g 1 1^3+g 0 0^3=g 1 0^3+g 0 1^3 ∧
    g 1 2^3+g 0 0^3=g 1 0^3+g 0 2^3 ∧
    g 2 2^3+g 0 0^3=g 2 0^3+g 0 2^3 := by
  refine ⟨?_,?_,?_⟩
  · change (7700*n)^3+(798*n)^3=(7182*n)^3+(4424*n)^3
    ring
  · change (9576*n)^3+(798*n)^3=(7182*n)^3+(7980*n)^3
    ring
  · change (11799*n)^3+(798*n)^3=(10431*n)^3+(7980*n)^3
    ring

theorem eight_missing_equation {n : ℤ} (hn : 5≤n) :
    let g := eightTable n
    g 2 1^3+g 0 0^3 < g 2 0^3+g 0 1^3 := by
  change (10688*n+1)^3+(798*n)^3 < (10431*n)^3+(4424*n)^3
  have h : 4*(10688*n+1)≤42753*n := by omega
  have cubed := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone h
  have npos : 0<n^3 := pow_pos (by omega) _
  nlinarith only [cubed,npos]

private theorem affine_cancel {d n a : ℤ} (h : d ∣ a*n+1) : IsCoprime d n := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,-a,by linear_combination -hk⟩

theorem eight_step_caps (n : ℤ) :
    (∀ d, RowSteps (eightTable n) d → d∣3626) ∧
    (∀ e, ColSteps (eightTable n) e → e∣6384) := by
  constructor
  · intro d row
    have v := row 2 0 1
    have h := row 0 0 1
    have vr : d∣257*n+1 := by
      change d∣10688*n+1-10431*n at v
      rwa [show 10688*n+1-10431*n=257*n+1 by ring] at v
    have hr : d∣n*3626 := by
      change d∣4424*n-798*n at h
      rwa [show 4424*n-798*n=n*3626 by ring] at h
    exact (affine_cancel vr).dvd_of_dvd_mul_left hr
  · intro e col
    have v := col 1 1 2
    have h := col 0 0 1
    have vr : e∣2988*n+1 := by
      change e∣10688*n+1-7700*n at v
      rwa [show 10688*n+1-7700*n=2988*n+1 by ring] at v
    have hr : e∣n*6384 := by
      change e∣7182*n-798*n at h
      rwa [show 7182*n-798*n=n*6384 by ring] at h
    exact (affine_cancel vr).dvd_of_dvd_mul_left hr

/-- This control defeats a uniform bound even when three of the four
independent cube equations are retained. The bound is stated before taking
the quotient by each squared step divisor. -/
theorem eight_unbounded_areas (M : ℤ) (mp : 0≤M) :
    ∃ n : ℤ, 5≤n ∧
      (∀ d, 0<d → RowSteps (eightTable n) d → M*d^2<rowArea (eightTable n) 0 2) ∧
      (∀ e, 0<e → ColSteps (eightTable n) e → M*e^2<colArea (eightTable n) 0 2) := by
  let n := M+5
  have hn : 5≤n := by dsimp [n]; omega
  have mn : M<n := by dsimp [n]; omega
  have h : rowArea (eightTable n) 0 2=3114594*n^2-7182*n := by
    simp [rowArea,WholeSquareSecantArea.area,eightTable]
    ring
  have v : colArea (eightTable n) 0 2=9006228*n^2 := by
    simp [colArea,rowArea,WholeSquareSecantArea.area,eightTable]
    ring
  have H : 3626^2*n≤rowArea (eightTable n) 0 2 := by
    rw [h]
    have r := mul_le_mul_of_nonneg_right hn (show 0≤n by omega)
    nlinarith only [r,hn]
  have V : 6384^2*n≤colArea (eightTable n) 0 2 := by
    rw [v]
    have r := mul_le_mul_of_nonneg_right hn (show 0≤n by omega)
    nlinarith only [r,hn]
  refine ⟨n,hn,?_,?_⟩
  · intro d dp row
    have b := Int.le_of_dvd (by decide : (0:ℤ)<3626) ((eight_step_caps n).1 d row)
    calc
      _ ≤ M*3626^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le b 2) mp
      _ < 3626^2*n := by nlinarith only [mul_lt_mul_of_pos_left mn (by decide : (0:ℤ)<3626^2)]
      _ ≤ _ := H
  · intro e ep col
    have b := Int.le_of_dvd (by decide : (0:ℤ)<6384) ((eight_step_caps n).2 e col)
    calc
      _ ≤ M*6384^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le b 2) mp
      _ < 6384^2*n := by nlinarith only [mul_lt_mul_of_pos_left mn (by decide : (0:ℤ)<6384^2)]
      _ ≤ _ := V

#print axioms eight_primitive
#print axioms eight_order
#print axioms eight_cube_equations
#print axioms eight_missing_equation
#print axioms eight_step_caps
#print axioms eight_unbounded_areas

end OMA.SemiMagicCubes.WholeSquareSecantClosure
