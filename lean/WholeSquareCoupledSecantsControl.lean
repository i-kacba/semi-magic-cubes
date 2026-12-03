import WholeSquareCoupledSecants

/-! Step-only compatibility permits both widths to grow with all six
secant determinants fixed, even in arbitrarily shallow primitive tables. -/
namespace OMA.SemiMagicCubes.WholeSquareCoupledSecants

open ResearchClaims PrimitiveRoots WholeSquareRootStepProduct
open WholeSquareMixedDistortion

def exampleGrid (n : ℤ) : Grid ℤ :=
  ![![n^2, n^2+15*n+25, n^2+30*n+35],
    ![n^2+16*n+5, n^2+25*n+24, n^2+34*n+34],
    ![n^2+32*n+26, n^2+35*n+33, n^2+38*n+37]]

theorem control_secants (n : ℤ) :
    rowArea (exampleGrid n) 0 1=60 ∧ rowArea (exampleGrid n) 1 2=6 ∧
    rowArea (exampleGrid n) 0 2=30 ∧ colArea (exampleGrid n) 0 1=66 ∧
    colArea (exampleGrid n) 1 2=6 ∧ colArea (exampleGrid n) 0 2=36 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp [rowArea,colArea,WholeSquareSecantArea.area,exampleGrid] <;> ring

theorem control_mixed (n : ℤ) :
    mixed (exampleGrid n) 0 0=6*(n+1) ∧ mixed (exampleGrid n) 0 1=6*n ∧
    mixed (exampleGrid n) 1 0=6*(n+2) ∧ mixed (exampleGrid n) 1 1=6*(n+1) ∧
    mixedDet (exampleGrid n)=36 := by
  let g := exampleGrid n
  have a : mixed g 0 0=6*(n+1) := by
    change g 0 1+g 1 0-g 0 0-g 1 1=_
    simp [g,exampleGrid]
    ring
  have b : mixed g 0 1=6*n := by
    change g 0 2+g 1 1-g 0 1-g 1 2=_
    simp [g,exampleGrid]
    ring
  have c : mixed g 1 0=6*(n+2) := by
    change g 1 1+g 2 0-g 1 0-g 2 1=_
    simp [g,exampleGrid]
    ring
  have d : mixed g 1 1=6*(n+1) := by
    change g 1 2+g 2 1-g 1 1-g 2 2=_
    simp [g,exampleGrid]
    ring
  refine ⟨a,b,c,d,?_⟩
  change mixedDet g=36
  rw [mixedDet,a,b,c,d]
  ring

theorem control_steps (n : ℤ) :
    (∀ d, RowSteps (exampleGrid n) d → d∣1) ∧
    (∀ e, ColSteps (exampleGrid n) e → e∣1) := by
  let g := exampleGrid n
  constructor
  · intro d step
    have a : g 2 1-g 2 0=3*n+7 := by simp [g,exampleGrid]; ring
    have b : g 2 2-g 2 1=3*n+4 := by simp [g,exampleGrid]; ring
    have ha := step 2 0 1
    have hb := step 2 1 2
    rw [a] at ha
    rw [b] at hb
    rw [show (1:ℤ)= (3*n+4)-((3*n+7)-(3*n+4))*(n+1) by ring]
    exact dvd_sub hb ((dvd_sub ha hb).mul_right (n+1))
  · intro e step
    have a : g 1 2-g 0 2=4*n-1 := by simp [g,exampleGrid]; ring
    have b : g 2 2-g 1 2=4*n+3 := by simp [g,exampleGrid]; ring
    have ha := step 2 0 1
    have hb := step 2 1 2
    rw [a] at ha
    rw [b] at hb
    rw [show (1:ℤ)= ((4*n+3)-(4*n-1))*n-(4*n-1) by ring]
    exact dvd_sub ((dvd_sub hb ha).mul_right n) ha

theorem control_primitive (n : ℤ) : Primitive (exampleGrid n) := by
  intro p hp h
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    ((control_steps n).1 p fun i j k => dvd_sub (h i k) (h i j))

theorem control_order {n : ℤ} (hn : 100≤n) :
    (exampleGrid n).Injective2 ∧ (∀ i j, 0<exampleGrid n i j) ∧
    (∀ i, StrictMono (exampleGrid n i)) ∧ (∀ j, StrictMono (fun i => exampleGrid n i j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k l h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [exampleGrid] at h ⊢ <;> omega
  · intro i j
    have h : 0<n^2 := sq_pos_of_pos (by omega)
    fin_cases i <;> fin_cases j <;> norm_num [exampleGrid] <;> omega
  · intro i j k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at h <;>
      norm_num [exampleGrid] <;> omega
  · intro j i k h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at h <;>
      norm_num [exampleGrid] <;> omega

theorem control_spans (n : ℤ) :
    hor (exampleGrid n)=30*n+35 ∧ ver (exampleGrid n)=32*n+26 ∧
    outside (exampleGrid n)=24*(n+1) := by
  simp [hor,ver,outside,exampleGrid]
  constructor
  · ring
  · constructor <;> ring

/-- This is the outer cubic identity used in the transfer to relative width.
The step-only family violates the exact inequality it would imply. -/
theorem control_fails_outer {n : ℤ} (hn : 100≤n) :
    (exampleGrid n 0 0)^3+(exampleGrid n 2 2)^3 ≠
      (exampleGrid n 0 2)^3+(exampleGrid n 2 0)^3 := by
  let g := exampleGrid n
  intro cube
  obtain ⟨_,pos,row,col⟩ := control_order hn
  have h : g 2 2 * outside g < 2*(hor g*ver g) :=
    rectangle_mixed_upper (pos 0 0) (row 0 (by decide)) (col 0 (by decide))
      (col 2 (by decide)) cube
  obtain ⟨w,t,s⟩ := control_spans n
  change g 2 2*(outside (exampleGrid n)) < 2*(hor (exampleGrid n)*ver (exampleGrid n)) at h
  rw [w,t,s] at h
  have hi : 2*((30*n+35)*(32*n+26)) ≤ 2046*n^2 := by
    have prod := mul_le_mul (show 30*n+35≤31*n by omega) (show 32*n+26≤33*n by omega)
      (show 0≤32*n+26 by omega) (show 0≤31*n by omega)
    nlinarith only [prod]
  have lo : 2400*n^2 ≤ g 2 2*(24*(n+1)) := by
    have e : g 2 2=n^2+38*n+37 := rfl
    rw [e]
    have p := mul_le_mul (show n^2≤n^2+38*n+37 by omega)
      (show 2400≤24*(n+1) by omega) (by decide : (0:ℤ)≤2400)
      (show 0≤n^2+38*n+37 by nlinarith only [sq_nonneg n,hn])
    nlinarith only [p]
  nlinarith only [h,hi,lo,sq_nonneg n]

theorem control_unbounded (M T : ℤ) :
    ∃ n : ℤ, 100≤n ∧ M<hor (exampleGrid n) ∧ M<ver (exampleGrid n) ∧
      T*(exampleGrid n 2 2-exampleGrid n 0 0)<exampleGrid n 0 0 := by
  let n : ℤ := max 100 (max (M+1) (40*(max T 0)+1))
  have hn : 100≤n := le_max_left _ _
  have hm : M+1≤n := (le_max_left _ _).trans (le_max_right _ _)
  have ht : 40*(max T 0)+1≤n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨w,t,_⟩ := control_spans n
  refine ⟨n,hn,by rw [w]; omega,by rw [t]; omega,?_⟩
  have d : exampleGrid n 2 2-exampleGrid n 0 0=38*n+37 := by simp [exampleGrid]; ring
  change T*(exampleGrid n 2 2-exampleGrid n 0 0)<n^2
  rw [d]
  have q : 0<38*n+37 := by omega
  calc
    _ ≤ (max T 0)*(38*n+37) := mul_le_mul_of_nonneg_right (le_max_left _ _) q.le
    _ ≤ (max T 0)*(40*n) :=
      mul_le_mul_of_nonneg_left (by omega) (le_max_right _ _)
    _ = (40*(max T 0))*n := by ring
    _ < n*n := mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = _ := by ring

#print axioms control_secants
#print axioms control_mixed
#print axioms control_steps
#print axioms control_primitive
#print axioms control_order
#print axioms control_spans
#print axioms control_fails_outer
#print axioms control_unbounded

end OMA.SemiMagicCubes.WholeSquareCoupledSecants
