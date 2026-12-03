import WholeSquareInterpolationConvex
import AxialGapSearch

/-! The six ordinary-root interpolation rows of a positive additive cube
grid are linearly independent. -/
namespace OMA.SemiMagicCubes.WholeSquareInterpolationRank

open ResearchClaims RootDeterminantUpper WholeSquareJointInterpolation WholeSquareDetRatio Set Filter
open scoped Topology BigOperators

theorem center_strict_convex_on {A B x z : ℝ} (ap : 0<A) (bp : 0<B)
    (dom : 0<x^3-A) : StrictConvexOn ℝ (Icc x z) (centerWeight A B) := by
  have cube : StrictMono (fun u : ℝ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have D (u : ℝ) (hu : x≤u) : 0<u^3-A := by
    linarith only [dom,cube.monotone hu]
  have od : IsOpen {u : ℝ | 0<u^3-A} :=
    isOpen_lt continuous_const ((continuous_id.pow 3).sub continuous_const)
  apply strictConvexOn_of_deriv2_pos' (convex_Icc x z)
  · intro u hu
    exact (center_deriv ap bp (D u hu.1)).continuousAt.continuousWithinAt
  · intro u hu
    have du := D u hu.1
    have near : ∀ᶠ v in 𝓝 u, 0<v^3-A :=
      od.mem_nhds (show u ∈ {v : ℝ | 0<v^3-A} from du)
    have eq : deriv (centerWeight A B) =ᶠ[𝓝 u] centerFirst A B :=
      near.mono fun v hv => (center_deriv ap bp hv).deriv
    have ed := ((center_first_deriv ap bp du).congr_of_eventuallyEq eq).deriv
    change 0<deriv (deriv (centerWeight A B)) u
    rw [ed]
    exact center_second_pos ap bp du

theorem center_strict_interpolation {A B x y z : ℝ} (ap : 0<A) (bp : 0<B)
    (dom : 0<x^3-A) (xy : x<y) (yz : y<z) :
    let t := (y-x)/(z-x)
    centerWeight A B y < (1-t)*centerWeight A B x+t*centerWeight A B z := by
  let t := (y-x)/(z-x)
  have xz := xy.trans yz
  have den := sub_pos.mpr xz
  have t0 : 0<t := div_pos (sub_pos.mpr xy) den
  have t1 : t<1 := (div_lt_iff₀ den).mpr (by linarith only [yz])
  have cv := center_strict_convex_on (z := z) ap bp dom
  have edge := cv.2 (show x ∈ Icc x z from ⟨le_rfl,xz.le⟩)
    (show z ∈ Icc x z from ⟨xz.le,le_rfl⟩) xz.ne
  have h := edge (a := 1-t) (b := t) (sub_pos.mpr t1) t0 (by ring)
  simp only [smul_eq_mul] at h
  have ex : (1-t)*x+t*z=y := by
    dsimp only [t]
    field_simp [den.ne']
    <;> ring
  simpa only [ex] using h

noncomputable def rowWeight (g : Grid ℝ) (i : Fin 3) : ℝ :=
  (g i 1-g i 0)/(g i 2-g i 0)

noncomputable def colWeight (g : Grid ℝ) (j : Fin 3) : ℝ :=
  (g 1 j-g 0 j)/(g 2 j-g 0 j)

/-- Equality of the right-side masses of the two corner interpolations
would force the opposite of this strict inequality. -/
theorem row_weight_strict {g : Grid ℝ} (hg : SortedRootGrid g) :
    rowWeight g 1 < (1-colWeight g 1)*rowWeight g 0+colWeight g 1*rowWeight g 2 := by
  let A := g 0 1^3-g 0 0^3
  let B := g 0 2^3-g 0 1^3
  have cube : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide : Odd 3)
  have ap : 0<A := sub_pos.mpr (cube (hg.2.2.1 0 (show (0:Fin 3)<1 by decide)))
  have bp : 0<B := sub_pos.mpr (cube (hg.2.2.1 0 (show (1:Fin 3)<2 by decide)))
  have el (i : Fin 3) : g i 1^3-A=g i 0^3 := by
    unfold A
    linarith only [hg.2.2.2.2 i 1]
  have er (i : Fin 3) : g i 1^3+B=g i 2^3 := by
    unfold B
    linarith only [hg.2.2.2.2 i 1,hg.2.2.2.2 i 2]
  have wt (i : Fin 3) : centerWeight A B (g i 1)=rowWeight g i := by
    have l : rootAt (-A) (g i 1)=g i 0 := by
      unfold rootAt
      rw [← sub_eq_add_neg,el i,cube_root_eq (hg.2.1 i 0)]
    have r : rootAt B (g i 1)=g i 2 := by
      unfold rootAt
      rw [er i,cube_root_eq (hg.2.1 i 2)]
    unfold centerWeight rowWeight
    rw [l,r]
  have dom : 0<g 0 1^3-A := by rw [el 0]; exact pow_pos (hg.2.1 0 0) 3
  have cv := center_strict_interpolation ap bp dom
    (hg.2.2.2.1 1 (show (0:Fin 3)<1 by decide))
    (hg.2.2.2.1 1 (show (1:Fin 3)<2 by decide))
  simpa only [wt,colWeight] using cv

/-- Coefficient of cell (j,k) in the interpolation equation of row i.
The same function with exchanged cell indices gives the column equation. -/
def axisCoeff (u : Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  if j=i then (if k=1 then 1 else if k=0 then -(1-u i) else -u i) else 0

def coefficientRows (s t : Fin 3 → ℝ) : Fin 3 ⊕ Fin 3 → (Fin 3 × Fin 3 → ℝ)
  | .inl i => fun p => axisCoeff s i p.1 p.2
  | .inr j => fun p => axisCoeff t j p.2 p.1

/-- The sums of just two corner coefficients already certify independence
when the middle-row weight has a strict interpolation inequality. -/
theorem independent_of_strict_interpolation (s t : Fin 3 → ℝ)
    (h : s 1 < (1-t 1)*s 0+t 1*s 2) :
    LinearIndependent ℝ (coefficientRows s t) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f comb
  let r (i : Fin 3) := f (.inl i)
  let c (j : Fin 3) := f (.inr j)
  have cell (i j : Fin 3) :
      (∑ k : Fin 3, r k*axisCoeff s k i j)+(∑ k : Fin 3, c k*axisCoeff t k j i)=0 := by
    simpa only [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, coefficientRows,r,c] using congrFun comb (i,j)
  have h11 : r 1+c 1=0 := by
    simpa [Fin.sum_univ_three, axisCoeff] using cell 1 1
  have r0 : r 0=(1-t 1)*c 1 := by
    have a := cell 0 1
    norm_num [Fin.sum_univ_three,axisCoeff] at a
    linear_combination a
  have r2 : r 2=t 1*c 1 := by
    have a := cell 2 1
    norm_num [Fin.sum_univ_three,axisCoeff,
      show (2:Fin 3)≠1 by decide,show (2:Fin 3)≠0 by decide] at a
    linear_combination a
  have c0 : c 0=(1-s 1)*r 1 := by
    have a := cell 1 0
    norm_num [Fin.sum_univ_three,axisCoeff] at a
    linear_combination a
  have c2 : c 2=s 1*r 1 := by
    have a := cell 1 2
    norm_num [Fin.sum_univ_three,axisCoeff,
      show (2:Fin 3)≠1 by decide,show (2:Fin 3)≠0 by decide] at a
    linear_combination a
  have a02 : r 0*(-s 0)+c 2*(-(1-t 2))=0 := by
    simpa [Fin.sum_univ_three,axisCoeff] using cell 0 2
  have a22 : r 2*(-s 2)+c 2*(-t 2)=0 := by
    simpa [Fin.sum_univ_three,axisCoeff] using cell 2 2
  have c1 : c 1= -r 1 := by linarith only [h11]
  rw [r0,c1,c2] at a02
  rw [r2,c1,c2] at a22
  have prod : r 1*((1-t 1)*s 0+t 1*s 2-s 1)=0 := by
    linear_combination a02+a22
  have r1z : r 1=0 := (mul_eq_zero.mp prod).resolve_right (sub_pos.mpr h).ne'
  have r0z : r 0=0 := by rw [r0,c1,r1z,neg_zero,mul_zero]
  have r2z : r 2=0 := by rw [r2,c1,r1z,neg_zero,mul_zero]
  have c0z : c 0=0 := by rw [c0,r1z,mul_zero]
  have c1z : c 1=0 := by rw [c1,r1z,neg_zero]
  have c2z : c 2=0 := by rw [c2,r1z,mul_zero]
  rintro (i|j)
  · fin_cases i
    · exact r0z
    · exact r1z
    · exact r2z
  · fin_cases j
    · exact c0z
    · exact c1z
    · exact c2z

theorem interpolation_independent {g : Grid ℝ} (hg : SortedRootGrid g) :
    LinearIndependent ℝ (coefficientRows (rowWeight g) (colWeight g)) :=
  independent_of_strict_interpolation _ _ (row_weight_strict hg)

theorem interpolation_rank {g : Grid ℝ} (hg : SortedRootGrid g) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (coefficientRows (rowWeight g) (colWeight g)))) = 6 := by
  rw [finrank_span_eq_card (interpolation_independent hg)]
  decide

#print axioms center_strict_convex_on
#print axioms center_strict_interpolation
#print axioms row_weight_strict
#print axioms independent_of_strict_interpolation
#print axioms interpolation_independent
#print axioms interpolation_rank

end OMA.SemiMagicCubes.WholeSquareInterpolationRank
