import WholeSquareTransversalSumHeight
import WholeSquareBiaxialDescentCubic

/-! Height bounds that retain the common divisors of all six strips. -/
namespace OMA.SemiMagicCubes.WholeSquareSixTwistHeight

open ResearchClaims WholeSquareBiaxialDescent
open WholeSquareTransversalSum.Height (height_fortieth thirteenth_cutoff)
open ThreeRationalTranslates (CubeFree)

/-- Divide each axial gap by the cube of any positive common divisor of
the six roots on its strip. The product of what remains exceeds Z^10. -/
theorem normalized_tenth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {c r : Axis → ℤ} (cp : ∀ s, 0<c s) (rp : ∀ s, 0<r s)
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j)
    (model : ∀ s, axisGap g s=(c s)^3*r s) : (g 2 2)^10 < ∏ s, r s := by
  let C := ∏ s, c s
  let R := ∏ s, r s
  have pos : 0<C := Finset.prod_pos fun i _ => cp i
  have rpos : 0<R := Finset.prod_pos fun i _ => rp i
  have full : SixGaps.gapProduct g = C^3*R := by
    rw [← prod_axisGap]
    simp_rw [model]
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  have det := Int.le_of_dvd (RootDeterminant.det_pos_int hg) (content_square_dvd_det hg prim divs)
  have detpower := (pow_le_pow_left₀ (sq_nonneg C) det 6).trans_lt
    (WholeSquareUniformGap.det_sixth_lt_product hg)
  have credit : C^9 < R := by
    apply lt_of_mul_lt_mul_left (a := C^3) _ (pow_nonneg pos.le 3)
    calc
      C^3*C^9 = (C^2)^6 := by ring
      _ < C^3*R := detpower.trans_eq full
  have result : ((g 2 2)^10)^4 < R^4 := by
    calc
      ((g 2 2)^10)^4 = (g 2 2)^40 := by ring
      _ < (C^3*R)^3 := full ▸ height_fortieth hg
      _ = C^9*R^3 := by ring
      _ < R*R^3 := mul_lt_mul_of_pos_right credit (pow_pos rpos 3)
      _ = R^4 := by ring
  exact lt_of_not_ge (fun bad => result.not_ge (pow_le_pow_left₀ rpos.le bad 4))

/-- Separating the comparison with the actual gap product allows applying
the new height bound directly to the cubefree twists. -/
theorem gap_le_twist_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (d m : Axis → ℕ) (md : ∀ s, 0 < m s) (dp : ∀ s, 0<d s) (df : ∀ s, CubeFree (d s))
    (models : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) :
    SixGaps.gapProduct g ≤ (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^4 := by
  let q (s : Axis) := jointDen g s (m s)
  let c (s : Axis) := m s/q s
  have fact (s) : c s*q s=m s := Nat.div_mul_cancel (jointDen_dvd g s _)
  have cp (s) : 0<c s := Nat.pos_of_mul_pos_right (show 0<c s*q s by rw [fact]; exact md s)
  have qp (s) : 0<q s := Nat.pos_of_dvd_of_pos (jointDen_dvd g s _) (md s)
  let C := ∏ s, (c s:ℤ)
  let Q := ∏ s, (q s:ℤ)
  let T := ∏ s, (d s:ℤ)
  have Qp : 0<Q := Finset.prod_pos fun i _ => by exact_mod_cast qp i
  have Tp : 0<T := Finset.prod_pos fun i _ => by exact_mod_cast dp i
  have cq : C^3 ≤ Q := Int.le_of_dvd Qp (opposite_product hg prim c cp
    (fun s i j h => recovered_scale_dvd g s (md s) i j h) d m md dp df models)
  have full : SixGaps.gapProduct g = T*(C^3*Q^3) := by
    rw [← prod_axisGap]
    have repr (s) : axisGap g s=(d s:ℤ)*((c s:ℤ)^3*(q s:ℤ)^3) := by
      rw [models,←fact s,Nat.cast_mul,mul_pow]
    simp_rw [repr]
    simp only [Finset.prod_mul_distrib,Finset.prod_pow,C,Q,T]
  calc
    SixGaps.gapProduct g = T*(C^3*Q^3) := full
    _ ≤ T*(Q*Q^3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cq (pow_nonneg Qp.le _)) Tp.le
    _ = _ := by change T*(Q*Q^3)=T*Q^4; ring

theorem twist_thirteenth_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (d m : Axis → ℕ) (md : ∀ s, 0 < m s) (dp : ∀ s, 0<d s) (df : ∀ s, CubeFree (d s))
    (models : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3) {K : ℤ}
    (cap : (∏ s, (d s:ℤ))*(∏ s, (jointDen g s (m s):ℤ))^4 ≤ K*(g 2 2)^13) :
    g 2 2 < K^3 :=
  thirteenth_cutoff hg ((gap_le_twist_product hg prim d m md dp df models).trans cap)

#print axioms normalized_tenth
#print axioms gap_le_twist_product
#print axioms twist_thirteenth_cutoff

end OMA.SemiMagicCubes.WholeSquareSixTwistHeight
