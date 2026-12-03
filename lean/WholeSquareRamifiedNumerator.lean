import WholeSquareQuarticNumerator
import WholeSquareRamifiedNumeratorLayouts
import WholeSquareRamifiedNumeratorDouble

/-! The original quartic numerator has no factor of three. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareRamifiedCofactor WholeSquareRamifiedNonunits WholeSquareQuarticNumerator
open WholeSquareDoubleLineCofactorAspect WholeSquareTwoAgreementResidual
open WholeSquareGapRemainder (remainder)

local notation "v" => padicValInt 3

theorem full_fit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    Fits g := by
  by_cases hu : ∀ i j, ¬ (3:ℤ)∣g i j
  · exact units_fit hg hu
  push Not at hu
  have ht := AxialSearch.transpose_grid hg
  have add : SixGaps.AdditiveCubes g := fun i j => hg.2.2.2.2 i j
  rcases support_classification add prim hu with ⟨r,h|h⟩|⟨c,h|h⟩|four|five
  · exact single_row_fit hg r h
  · exact (fits_transpose g).mp (double_column_fit ht (c:=r) (fun i j => h j i))
  · exact (fits_transpose g).mp (single_row_fit ht c h)
  · exact double_column_fit hg (c:=c) (fun i j => h j i)
  · exact four_fit hg four
  · exact five_fit hg five

theorem valuation_zero {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    v (numerator g 1)=0 := by
  let Δ := SixGaps.gapProduct g
  let K := minor g
  let D := (Matrix.of g).det
  let J := rootSteps g
  let W := weight g
  let G : ℤ := Int.gcd (Δ^2) W
  let N := numerator g 1
  have dp : 0<Δ := ResidualGapProduct.gapProduct_pos hg
  have kp : 0<K := minor_pos_int hg
  have dd : 0<D := RootDeterminant.det_pos_int hg
  have jp : 0<J := steps_pos hg
  have gp : 0<G := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ (pow_ne_zero _ dp.ne'))
  have e : N*G=Δ^2 := by
    unfold N numerator remainder
    rw [one_mul]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have np : 0<N := pos_of_mul_pos_left (e.symm ▸ pow_pos dp 2) gp.le
  have orderΔ : v (Δ^2)=2*v Δ := val_pow dp.ne' 2
  have orderW : v W=2*(v K+v D)+v J := by
    change v ((K*D)^2*J)=_
    rw [padicValInt.mul (pow_ne_zero _ (mul_ne_zero kp.ne' dd.ne')) jp.ne',
      val_pow (mul_ne_zero kp.ne' dd.ne'),padicValInt.mul kp.ne' dd.ne']
  have fits := full_fit hg prim
  change 2*v Δ≤v J+2*(v K+v D) at fits
  have le : v (Δ^2)≤v W := by omega
  have credit : v (Δ^2)≤v G := depth_le gp.ne' (Int.dvd_coe_gcd (padicValInt_dvd _) (depth_dvd le))
  have z := congrArg (padicValInt 3) e
  rw [padicValInt.mul np.ne' gp.ne'] at z
  change v N=0
  omega

theorem numerator_dvd_split {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) : numerator g 1 ∣ (splitCofactor g S)^2 := by
  let N := numerator g 1
  have nz : 0<N := by
    have h := numerator_floor hg (by decide : (0:ℤ)<1)
    rw [one_mul] at h
    exact (sq_nonneg _).trans_lt h
  have no : ¬ (3:ℤ)∣N := fun d => by
    have h := depth_pos nz.ne' d
    have z := valuation_zero hg prim
    change v N=0 at z
    omega
  have c : IsCoprime N ((ramifiedPart g S)^2) := by
    have e := (Int.prime_three.coprime_iff_not_dvd.mpr no).symm
    exact e.pow_right.pow_right
  have d := numerator_dvd hg prim hs
  rw [←split_factor g S,mul_pow] at d
  exact c.dvd_of_dvd_mul_right d

theorem numerator_split_support {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (pr : p.Prime) (d : (p:ℤ)∣numerator g 1) : p%3=1 := by
  have hs : Eligible g ∅ := by intro q h; simp at h
  exact split_support hg ∅ pr ((Nat.prime_iff_prime_int.mp pr).dvd_of_dvd_pow
    (d.trans (numerator_dvd_split hg prim hs)))

theorem split_step_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) :
    (SixGaps.gapProduct g)^2∣(splitCofactor g S)^2*weight g := by
  let Δ := SixGaps.gapProduct g
  have e : numerator g 1*(Int.gcd (Δ^2) (weight g):ℤ)=Δ^2 := by
    unfold numerator remainder
    rw [one_mul]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  change Δ ^ 2 ∣ (splitCofactor g S) ^ 2 * weight g
  rw [←e]
  exact mul_dvd_mul (numerator_dvd_split hg prim hs) (Int.gcd_dvd_right _ _)

theorem split_quartic_floor {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) : 4*g 2 2^4<splitCofactor g S := by
  have qp := split_pos hg S
  have m := Int.le_of_dvd (pow_pos qp 2) (numerator_dvd_split hg prim hs)
  have h := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at h
  exact lt_of_pow_lt_pow_left₀ 2 qp.le (h.trans_le m)

#print axioms full_fit
#print axioms valuation_zero
#print axioms numerator_dvd_split
#print axioms numerator_split_support
#print axioms split_step_dvd
#print axioms split_quartic_floor

end OMA.SemiMagicCubes.WholeSquareRamifiedNumerator
