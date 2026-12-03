import WholeSquareQuarticCofactor
import WholeSquareAffineMinorResidual

/-! Consequences of the quartic cofactor floor for a single proposed
carrier, and for grids whose smallest and largest roots are close. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticCarrier

open ResearchClaims WholeSquareQuarticCofactor WholeSquareDoubleLineCofactorAspect
open WholeSquareTwoAgreementResidual WholeSquareMixedMinor

/-- Four adjacent increases each have size at least ten million. -/
theorem height_at_least {g : Grid ℤ} (hg : SortedRootGrid g) : 342≤g 2 2 := by
  have a := (SparseGapCompletion.axial_gap_ge hg 0 0 1 (by decide)).1
  have b := (SparseGapCompletion.axial_gap_ge hg 0 1 2 (by decide)).1
  have c := (SparseGapCompletion.axial_gap_ge hg 2 0 1 (by decide)).2
  have d := (SparseGapCompletion.axial_gap_ge hg 2 1 2 (by decide)).2
  by_contra! h
  have up : g 2 2≤341 := by omega
  have pow := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone up
  linarith only [a,b,c,d,pow,pow_pos (hg.2.1 0 0) 3]

theorem numerical_floor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) : 1368*g 2 2^3 < afterInert g S := by
  have num : (1368:ℤ)≤4*g 2 2 := by linarith only [height_at_least hg]
  calc
    _ ≤ (4*g 2 2)*g 2 2^3 := mul_le_mul_of_nonneg_right num (pow_nonneg (hg.2.1 2 2).le 3)
    _ = 4*g 2 2^4 := by ring
    _ < _ := quartic_floor hg prim hs

/-- No positive cube of a value at most eleven heights contains the cofactor. -/
theorem no_short_cube {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {L : ℤ} (lp : 0<L) (size : L≤11*g 2 2) :
    ¬ afterInert g S ∣ L^3 := by
  intro d
  have z : 0<g 2 2^3 := pow_pos (hg.2.1 2 2) 3
  have h := (Int.le_of_dvd (pow_pos lp 3) d).trans
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone size)
  nlinarith only [numerical_floor hg prim hs,h,z]

def marker (g : Grid ℤ) (i j : Fin 3) := (∑ k, ∑ l, g k l)-3*g i j

theorem marker_size {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    0 < marker g i j ∧ marker g i j < 9*g 2 2 := by
  have le (k l : Fin 3) : g k l ≤ g 2 2 :=
    ((hg.2.2.1 k).monotone (show l≤2 by omega)).trans ((hg.2.2.2.1 2).monotone (show k≤2 by omega))
  have cross (k : Fin 3) (hk : k<2) : g 2 2 < g k 2+g 2 k := by
    have e : g k k^3+g 2 2^3=g k 2^3+g 2 k^3 := by linarith only [AxialSearch.rectangle hg k 2 k 2]
    have h := mixed_difference_pos _ _ _ _ (hg.2.1 k k) (hg.2.2.1 k hk) (hg.2.2.2.1 k hk) e
    linarith only [h,hg.2.1 k k]
  have pos := hg.2.1
  unfold marker
  simp only [Fin.sum_univ_three]
  constructor
  · linarith only [cross 0 (by decide),cross 1 (by decide),le i j,pos 0 0,pos 0 1,pos 1 0,pos 1 1]
  · linarith only [le 0 0,le 0 1,le 0 2,le 1 0,le 1 1,le 1 2,le 2 0,le 2 1,pos i j]

/-- Every individual center leaves a cofactor. Its size increases with height. -/
theorem marker_complement {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) (i j : Fin 3) :
    ¬ afterInert g S ∣ (marker g i j)^3 ∧
    4*g 2 2 < 729*WholeSquareGapRemainder.remainder (afterInert g S) ((marker g i j)^3) := by
  obtain ⟨p,h⟩ := marker_size hg i j
  have cap : marker g i j≤11*g 2 2 := by linarith only [h,hg.2.1 2 2]
  refine ⟨no_short_cube hg prim hs p cap, cubic_remainder hg prim hs (pow_pos p 3) ?_⟩
  have u := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone h.le
  nlinarith only [u]

/-- The factor containing the arm roots survives the width-dependent estimate for the mixed minor. -/
theorem width_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) :
    (g 1 2*g 2 1)*g 2 2^8 < afterInert g S*(g 2 2-g 0 0)^6 := by
  let e := g 1 1
  let u := g 1 2
  let v := g 2 1
  let Z := g 2 2
  let E := afterInert g S
  let K := minor g
  let D := (Matrix.of g).det
  have p := hg.2.1
  have ep : 0<E := WholeSquareUncreditedGap.Q_pos hg S
  have bound : D<e*u*v := WholeSquareQuarticCofactor.det_bound hg
  have w : (e*u^2*v^2)*Z^4 < E*(K*D) := weighted_height hg prim hs
  have low : (u*v)*Z^4 < E*K := by
    apply lt_of_mul_lt_mul_left (a:=e*u*v) _ (mul_pos (mul_pos (p 1 1) (p 1 2)) (p 2 1)).le
    nlinarith only [w,mul_lt_mul_of_pos_left bound (mul_pos ep (minor_pos_int hg))]
  have h : K*Z^4 < (Z-g 0 0)^6 := WholeSquareAffineMinorResidual.minor_width hg
  calc
    _ = ((u*v)*Z^4)*Z^4 := by dsimp [u,v,Z]; ring
    _ < (E*K)*Z^4 := mul_lt_mul_of_pos_right low (pow_pos (p 2 2) 4)
    _ = E*(K*Z^4) := by ring
    _ < _ := mul_lt_mul_of_pos_left h ep

#print axioms height_at_least
#print axioms numerical_floor
#print axioms no_short_cube
#print axioms marker_size
#print axioms marker_complement
#print axioms width_budget

end OMA.SemiMagicCubes.WholeSquareQuarticCarrier
