import Scale133GenusTwoGlobalQuadrics

/-! The norm in the descent cubic in power coordinates, and its two factors
at an embedding that selects a linear factor. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitImage

open Scale133Local

noncomputable section

def elem (a b c : F) : L := ι a+ι b*θ+ι c*θ^2

theorem coordinates (a b c : F) : cubicBasis.equivFun (elem a b c)=![a,b,c] := by
  apply cubicBasis.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,power_coordinates]
  rfl

theorem exists_coordinates (u : L) : ∃ a b c : F, u=elem a b c := by
  let z := cubicBasis.equivFun u
  exact ⟨z 0,z 1,z 2,(cubicBasis.equivFun.symm_apply_apply u).symm.trans (power_coordinates z)⟩

def col (a b c : F) (j : Fin 3) : Fin 3 → F :=
  let k := Scale133Global.k F
  ![![a,b,c],![-c*k^2,a+6*c*k,b-9*c],
    ![-b*k^2+9*c*k^2,6*b*k-c*(54*k+k^2),a-9*b+c*(81+6*k)]] j

theorem multiply_basis (a b c : F) (j : Fin 3) : elem a b c*cubicBasis j =
    elem (col a b c j 0) (col a b c j 1) (col a b c j 2) := by
  rw [cubicBasis_apply]
  fin_cases j
  · change elem a b c*θ^0=elem a b c
    simp
  · change elem a b c*θ^1=elem (-c*(k F)^2) (a+6*c*k F) (b-9*c)
    simp only [elem,map_neg,map_mul,map_pow,map_add,map_ofNat,map_sub]
    linear_combination (ι c)*theta_equation
  · change elem a b c*θ^2=elem (-b*(k F)^2+9*c*(k F)^2) (6*b*k F-c*(54*k F+(k F)^2)) (a-9*b+c*(81+6*k F))
    simp only [elem,map_neg,map_mul,map_pow,map_add,map_ofNat,map_sub]
    linear_combination (ι b+ι c*(θ-9))*theta_equation

def normForm {K : Type*} [CommRing K] (k a b c : K) :=
  a^3-9*a^2*b+12*a^2*c*k+81*a^2*c-6*a*b^2*k+3*a*b*c*k^2+54*a*b*c*k+
  18*a*c^2*k^2-b^3*k^2+9*b^2*c*k^2+6*b*c^2*k^3+c^3*k^4

theorem norm_elem (a b c : F) : Algebra.norm F (elem a b c)=normForm (k F) a b c := by
  have entry (i j : Fin 3) : Algebra.leftMulMatrix cubicBasis (elem a b c) i j=col a b c j i := by
    rw [Algebra.leftMulMatrix_eq_repr_mul,multiply_basis]
    change cubicBasis.equivFun _ i=_
    rw [coordinates]
    fin_cases i <;> rfl
  rw [Algebra.norm_eq_matrix_det cubicBasis,Matrix.det_fin_three]
  simp_rw [entry]
  change (a)*(a+6*c*k F)*(a-9*b+c*(81+6*k F))
    -(a)*(6*b*k F-c*(54*k F+(k F)^2))*(b-9*c)
    -(-c*(k F)^2)*(b)*(a-9*b+c*(81+6*k F))
    +(-c*(k F)^2)*(6*b*k F-c*(54*k F+(k F)^2))*(c)
    +(-b*(k F)^2+9*c*(k F)^2)*(b)*(b-9*c)
    -(-b*(k F)^2+9*c*(k F)^2)*(a+6*c*k F)*(c)=_
  unfold normForm
  ring

def sigma {K : Type*} [CommRing K] (t : K) := -9-t
def piCoeff {K : Type*} [CommRing K] (k t : K) := t^2+9*t-6*k
def quadFactor {K : Type*} [CommRing K] (k t a b c : K) :=
  let m := a-c*piCoeff k t
  let n := b+c*sigma t
  m^2+m*n*sigma t+n^2*piCoeff k t

theorem norm_factor {K : Type*} [Field K] (k t a b c : K) (h : t^3+9*t^2-6*k*t+k^2=0) :
    normForm k a b c=(a+b*t+c*t^2)*quadFactor k t a b c := by
  dsimp only [normForm,quadFactor,sigma,piCoeff] at *
  linear_combination (3*a*b*c-18*a*c^2-b^3+9*b^2*c+6*b*c^2*k+c^3*k^2+
    6*c^3*k*t-c^3*t^3-9*c^3*t^2)*h

#print axioms elem
#print axioms coordinates
#print axioms exists_coordinates
#print axioms col
#print axioms multiply_basis
#print axioms normForm
#print axioms norm_elem
#print axioms sigma
#print axioms piCoeff
#print axioms quadFactor
#print axioms norm_factor

end
end OMA.SemiMagicCubes.Scale133Global.UnitImage
