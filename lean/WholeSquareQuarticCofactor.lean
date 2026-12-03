import WholeSquareCofactorStepBudget
import WholeSquareTransversalSumNorm
import WholeSquareUncreditedGap

/-! A height-four lower bound for the full cofactor after inert extraction. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticCofactor

open ResearchClaims WholeSquareMixedMinor WholeSquareLineContentHeight WholeSquarePairContentHeight
open WholeSquareDoubleLineCofactorAspect WholeSquareTwoAgreementResidual

def armProduct (g : Grid ℤ) := g 1 1 * g 1 2^2 * g 2 1^2

private theorem pair_bound {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3} (ik : i<k) :
    rootStepProduct g i k * (g k 1 * g k 2^2) < (g k 0^3 - g i 0^3)^2 := by
  let d (j : Fin 3) := g k j-g i j
  let H := g k 0^3-g i 0^3
  have dp (j) : 0<d j := sub_pos.mpr (hg.2.2.2.1 j ik)
  have ep (j) := hg.2.1 k j
  have edge (j) : d j*g k j^2 < H := by
    have extra := mul_pos (dp j) (add_pos (mul_pos (hg.2.1 i j) (ep j)) (pow_pos (hg.2.1 i j) 2))
    have rect := AxialSearch.rectangle hg i k j 0
    dsimp [d,H] at *
    nlinarith only [extra,rect]
  have first : d 0 < g k 1 := (sub_lt_self _ (hg.2.1 i 0)).trans (hg.2.2.1 k (by decide))
  have p := mul_pos (dp 2) (pow_pos (ep 2) 2)
  calc
    _ = (d 0*(g k 1*d 1))*(d 2*g k 2^2) := by
      simp only [rootStepProduct,Fin.prod_univ_three,d]
      ring
    _ < (d 1*g k 1^2)*(d 2*g k 2^2) := by
      have h := mul_lt_mul_of_pos_right first (mul_pos (ep 1) (dp 1))
      apply mul_lt_mul_of_pos_right _ p
      nlinarith only [h]
    _ < H^2 := by
      rw [pow_two H]
      exact mul_lt_mul'' (edge 1) (edge 2) (mul_pos (dp 1) (pow_pos (ep 1) 2)).le p.le

private theorem steps_pos {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3} (ik : i<k) :
    0<rootStepProduct g i k := Finset.prod_pos fun j _ => sub_pos.mpr (hg.2.2.2.1 j ik)

private theorem axis_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    allRootSteps g * (armProduct g * g 2 2^4) < (∏ r, SixGaps.gap g r)^2 := by
  let f (i k : Fin 3) := rootStepProduct g i k * (g k 1*g k 2^2)
  have fp {i k : Fin 3} (h : i<k) : 0<f i k :=
    mul_pos (steps_pos hg h) (mul_pos (hg.2.1 k 1) (pow_pos (hg.2.1 k 2) 2))
  have a : (0:Fin 3)<1 := by decide
  have b : (0:Fin 3)<2 := by decide
  have c : (1:Fin 3)<2 := by decide
  have ab := mul_lt_mul'' (pair_bound hg a) (pair_bound hg b) (fp a).le (fp b).le
  have abc := mul_lt_mul'' ab (pair_bound hg c) (mul_pos (fp a) (fp b)).le (fp c).le
  calc
    _ = f 0 1*f 0 2*f 1 2 := by dsimp [f,allRootSteps,armProduct]; ring
    _ < _ := by
      rw [Fin.prod_univ_three]
      change _ < ((g 1 0^3-g 0 0^3)*(g 2 0^3-g 0 0^3)*(g 2 0^3-g 1 0^3))^2
      simpa only [mul_pow] using abc

theorem gap_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    rootSteps g * (armProduct g * g 2 2^4)^2 < (SixGaps.gapProduct g)^2 := by
  have pos (f : Grid ℤ) (hf : SortedRootGrid f) : 0<allRootSteps f :=
    mul_pos (mul_pos (steps_pos hf (by decide)) (steps_pos hf (by decide))) (steps_pos hf (by decide))
  have axisPos (f : Grid ℤ) (hf : SortedRootGrid f) : 0<allRootSteps f*(armProduct f*f 2 2^4) :=
    mul_pos (pos f hf) (mul_pos (mul_pos (mul_pos (hf.2.1 1 1) (pow_pos (hf.2.1 1 2) 2))
      (pow_pos (hf.2.1 2 1) 2)) (pow_pos (hf.2.1 2 2) 4))
  have ht := AxialSearch.transpose_grid hg
  have h := mul_lt_mul'' (axis_bound hg) (axis_bound ht) (axisPos g hg).le (axisPos _ ht).le
  calc
    _ = (allRootSteps g*(armProduct g*g 2 2^4)) *
        (allRootSteps (SixGaps.transpose g)*(armProduct (SixGaps.transpose g)*g 2 2^4)) := by
      simp only [armProduct,rootSteps,SixGaps.transpose]
      ring
    _ < (∏ r, SixGaps.gap g r)^2*(∏ r, SixGaps.gap (SixGaps.transpose g) r)^2 := h
    _ = _ := by rw [SixGaps.gapProduct,mul_pow]

private theorem crossed {g : Grid ℤ} (hg : SortedRootGrid g) {i k j l : Fin 3}
    (ik : i<k) (jl : j<l) : g i j*g k l<g i l*g k j := by
  have h := WholeSquareTransversalSum.Product.sorted_minor (g i j) (g i l) (g k j) (g k l) (hg.2.1 i j)
    (hg.2.2.1 i jl) (hg.2.2.2.1 j ik) (by linarith only [AxialSearch.rectangle hg i k j l])
  linarith only [h,hg.2.1 i j]

theorem det_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Matrix.of g).det < g 1 1*g 1 2*g 2 1 := by
  have a := mul_lt_mul_of_pos_left (crossed hg (by decide : (1:Fin 3)<2) (by decide : (1:Fin 3)<2)) (hg.2.1 0 0)
  have b := mul_lt_mul_of_pos_left (crossed hg (by decide : (1:Fin 3)<2) (by decide : (0:Fin 3)<1)) (hg.2.1 0 2)
  have h := mul_lt_mul'' (hg.2.2.2.1 1 (by decide : (0:Fin 3)<1))
    (hg.2.2.1 2 (by decide : (0:Fin 3)<1)) (hg.2.1 0 1).le (hg.2.1 2 0).le
  rw [Matrix.det_fin_three]
  dsimp only [Matrix.of_apply]
  nlinarith only [a,b,mul_lt_mul_of_pos_right h (hg.2.1 1 2),
    mul_pos (mul_pos (hg.2.1 0 1) (hg.2.1 1 0)) (hg.2.1 2 2)]

private theorem minor_bound {g : Grid ℤ} (hg : SortedRootGrid g) : 4*minor g < g 1 2*g 2 1 := by
  have pos (i j : Fin 2) : 0<WholeSquareMixedMinor.m g i j := mixed_difference_pos _ _ _ _
    (hg.2.1 i.castSucc j.castSucc) (hg.2.2.1 i.castSucc j.castSucc_lt_succ)
    (hg.2.2.2.1 j.castSucc i.castSucc_lt_succ)
    (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
  let x := WholeSquareMixedMinor.m g 0 0
  let y := WholeSquareMixedMinor.m g 1 1
  have small : x < g 1 1 := by
    change g 0 1+g 1 0-g 0 0-g 1 1<g 1 1
    linarith only [hg.2.1 0 0,hg.2.2.2.1 1 (by decide : (0:Fin 3)<1),
      hg.2.2.1 1 (by decide : (0:Fin 3)<1)]
  have h : g 1 1+y<g 1 2 := by
    change g 1 1+(g 1 2+g 2 1-g 1 1-g 2 2)<g 1 2
    linarith only [hg.2.2.1 2 (by decide : (1:Fin 3)<2)]
  have v : g 1 1+y<g 2 1 := by
    change g 1 1+(g 1 2+g 2 1-g 1 1-g 2 2)<g 2 1
    linarith only [hg.2.2.2.1 2 (by decide : (1:Fin 3)<2)]
  have k : minor g < x*y := sub_lt_self _ (mul_pos (pos 0 1) (pos 1 0))
  have yp : 0<y := pos 1 1
  have nonneg := (add_pos (hg.2.1 1 1) yp).le
  nlinarith only [k,mul_lt_mul_of_pos_right small yp,sq_nonneg (g 1 1-y),
    mul_lt_mul'' h v nonneg nonneg]

theorem determinant_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*(minor g*(Matrix.of g).det) < armProduct g := by
  have h := mul_lt_mul'' (minor_bound hg) (det_bound hg)
    (mul_nonneg (by decide : (0:ℤ)≤4) (minor_pos_int hg).le) (RootDeterminant.det_pos_int hg).le
  calc
    _ = (4*minor g)*(Matrix.of g).det := by ring
    _ < (g 1 2*g 2 1)*(g 1 1*g 1 2*g 2 1) := h
    _ = _ := by unfold armProduct; ring

theorem weighted_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) :
    armProduct g*g 2 2^4 < afterInert g S*(minor g*(Matrix.of g).det) := by
  have ep := WholeSquareUncreditedGap.Q_pos hg S
  have e := WholeSquareCofactorStepBudget.step_budget hg prim hs
  have w := (gap_budget hg).trans_le e
  have sp : 0≤rootSteps g := by
    have p (f : Grid ℤ) (hf : SortedRootGrid f) : 0≤allRootSteps f :=
      (mul_pos (mul_pos (steps_pos hf (by decide)) (steps_pos hf (by decide))) (steps_pos hf (by decide))).le
    exact mul_nonneg (p g hg) (p _ (AxialSearch.transpose_grid hg))
  apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ep.le (mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)).le)
  rw [mul_pow (afterInert g S)]
  exact lt_of_mul_lt_mul_right (by simpa only [mul_comm (rootSteps g)] using w : _*(rootSteps g)<_*rootSteps g) sp

theorem quartic_floor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) : 4*(g 2 2)^4 < afterInert g S := by
  let A := armProduct g
  let T := minor g*(Matrix.of g).det
  let E := afterInert g S
  have ap : 0<A := mul_pos (mul_pos (hg.2.1 1 1) (pow_pos (hg.2.1 1 2) 2)) (pow_pos (hg.2.1 2 1) 2)
  have h : A*g 2 2^4<E*T := weighted_height hg prim hs
  have u : 4*T<A := determinant_bound hg
  have eu := mul_lt_mul_of_pos_left u (WholeSquareUncreditedGap.Q_pos hg S)
  apply lt_of_mul_lt_mul_left (a:=A) _ ap.le
  nlinarith only [h,eu]

theorem cubic_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {C : ℤ} (upper : afterInert g S≤C*g 2 2^3) :
    4*g 2 2<C := by
  have h := (quartic_floor hg prim hs).trans_le upper
  apply lt_of_mul_lt_mul_right (a:=(g 2 2)^3) _ (pow_nonneg (hg.2.1 2 2).le 3)
  nlinarith only [h]

/-- Remove the gcd with any positive carrier of cubic size, including a
single gap or a cubed linear form. The remainder still controls height. -/
theorem cubic_remainder {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {C V : ℤ} (vp : 0<V) (size : V≤C*g 2 2^3) :
    4*g 2 2 < C*WholeSquareGapRemainder.remainder (afterInert g S) V := by
  let E := afterInert g S
  let G : ℤ := Int.gcd E V
  let R := WholeSquareGapRemainder.remainder E V
  have gp : 0<G := by dsimp [G]; exact_mod_cast Int.gcd_pos_of_ne_zero_right E vp.ne'
  have eqn : R*G=E := Int.ediv_mul_cancel (Int.gcd_dvd_left E V)
  have rp : 0<R := pos_of_mul_pos_left (eqn.symm ▸ WholeSquareUncreditedGap.Q_pos hg S) gp.le
  have gv : G≤V := Int.le_of_dvd vp (Int.gcd_dvd_right E V)
  apply cubic_cutoff hg prim hs
  calc
    E = R*G := eqn.symm
    _ ≤ R*(C*g 2 2^3) := mul_le_mul_of_nonneg_left (gv.trans size) rp.le
    _ = _ := by ring

#print axioms pair_bound
#print axioms axis_bound
#print axioms gap_budget
#print axioms det_bound
#print axioms determinant_bound
#print axioms weighted_height
#print axioms quartic_floor
#print axioms cubic_cutoff
#print axioms cubic_remainder

end OMA.SemiMagicCubes.WholeSquareQuarticCofactor
