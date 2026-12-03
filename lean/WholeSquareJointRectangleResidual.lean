import WholeSquareJointValuation
import WholeSquareRectangleContentResidual

/-! The joint residual after removing the remaining inert rectangle factors. -/
namespace OMA.SemiMagicCubes.WholeSquareJointRectangleResidual

open ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedResidualHeight
open WholeSquareCombinedPairResidual WholeSquareJointResidual WholeSquareRectangleContent
open scoped BigOperators

noncomputable def rectangleFactor (g : Grid ℤ) : ℤ :=
  Int.gcd (beyond g) (rectanglePart g (residual g))

noncomputable def rectangleFree (g : Grid ℤ) : ℤ := beyond g / rectangleFactor g

theorem factor_rectangle (g : Grid ℤ) : rectangleFactor g * rectangleFree g = beyond g := by
  rw [rectangleFree, mul_comm]
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem rectangleFactor_pos {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < rectangleFactor g := by
  unfold rectangleFactor
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (rectanglePart g (residual g)) (beyond_pos hg).ne'

theorem rectangleFree_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < rectangleFree g := by
  have h := beyond_pos hg
  rw [← factor_rectangle] at h
  exact pos_of_mul_pos_right h (rectangleFactor_pos hg).le

theorem delta_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    (2 : ℤ)^12 * (SixGaps.gapProduct g)^4 < (rectangleFree g)^18 := by
  let Δ := SixGaps.gapProduct g
  let L := extracted g
  let T := rectanglePart g (residual g)
  let A := rectangleFactor g
  let V := rectangleFree g
  have lp : 0 < L := extracted_pos hg
  have ap : 0 < A := rectangleFactor_pos hg
  have vp : 0 < V := rectangleFree_pos hg
  have dp : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  have tp : 0 < T := by
    change 0 < blockProduct g (fun _ p => padicValInt p (residual g))
    unfold blockProduct
    apply Finset.prod_pos
    intro q _
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast ((mem_blockPrimes hg q p).mp hp).1.pos) _
  have le : A ≤ T := Int.le_of_dvd tp (Int.gcd_dvd_right _ _)
  have square : (L*A)^2 < Δ :=
    (pow_le_pow_left₀ (mul_nonneg lp.le ap.le) (mul_le_mul_of_nonneg_left le lp.le) 2).trans_lt
      (residual_rectangle_delta hg (show 1 ≤ L by omega) (extracted_le_incidence hg))
  have coeff : (L*A)^18 < Δ^9 := by
    simpa only [← pow_mul] using
      pow_lt_pow_left₀ square (pow_nonneg (mul_nonneg lp.le ap.le) 2) (by decide : 9 ≠ 0)
  have lower := WholeSquareJointResidual.delta_lower hg
  rw [← factor_rectangle g] at lower
  have low : (2 : ℤ)^12 * Δ^13 < (L*A)^18 * V^18 := by
    simpa only [← mul_assoc, mul_pow] using lower
  apply lt_of_mul_lt_mul_right (a := Δ^9) _ (pow_nonneg dp.le 9)
  calc
    ((2 : ℤ)^12 * Δ^4) * Δ^9 = (2 : ℤ)^12 * Δ^13 := by ring
    _ < (L*A)^18 * V^18 := low
    _ ≤ Δ^9 * V^18 := mul_le_mul_of_nonneg_right coeff.le (pow_nonneg vp.le 18)
    _ = V^18 * Δ^9 := mul_comm _ _

private theorem gap_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    4 * (minGap g)^6 ≤ SixGaps.gapProduct g := by
  apply WholeSquareUniformGap.product_floor (minGap_pos hg)
  intro s hs
  unfold minGap
  fin_cases s
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_left _ _)⟩
  · exact (hs rfl).elim
  · exact ⟨(min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩

theorem gap_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    (2 : ℤ)^20 * (minGap g)^24 < (rectangleFree g)^18 := by
  let H := minGap g
  have hp := minGap_pos hg
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * H^6) (gap_floor hg) 4
  calc
    (2 : ℤ)^20 * H^24 = (2 : ℤ)^12 * (4 * H^6)^4 := by ring
    _ ≤ (2 : ℤ)^12 * (SixGaps.gapProduct g)^4 := mul_le_mul_of_nonneg_left h (by decide)
    _ < (rectangleFree g)^18 := delta_lower hg

theorem gap_of_linear_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : rectangleFree g ≤ C * minGap g) : (2 : ℤ)^20 * (minGap g)^6 < C^18 := by
  let H := minGap g
  have hp := minGap_pos hg
  have upper := pow_le_pow_left₀ (rectangleFree_pos hg).le cap 18
  apply lt_of_mul_lt_mul_right (a := H^18) _ (pow_nonneg hp.le 18)
  calc
    ((2 : ℤ)^20 * H^6) * H^18 = (2 : ℤ)^20 * H^24 := by ring
    _ < (rectangleFree g)^18 := gap_lower hg
    _ ≤ (C * H)^18 := upper
    _ = C^18 * H^18 := mul_pow _ _ _

theorem valuation_of_not_inert {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hi : p % 3 ≠ 2) :
    padicValInt p (rectangleFree g) = padicValInt p (beyond g) := by
  let : Fact p.Prime := ⟨hp⟩
  have pp := Nat.prime_iff_prime_int.mp hp
  have h : ¬ (p : ℤ) ∣ rectanglePart g (residual g) := by
    unfold rectanglePart blockProduct
    apply pp.not_dvd_finsetProd
    intro q _
    apply pp.not_dvd_finsetProd
    intro r hr d
    have pd : p ∣ r := by exact_mod_cast pp.dvd_of_dvd_pow d
    obtain ⟨hrp, hrmod, _⟩ := (mem_blockPrimes hg q r).mp hr
    exact hi ((Nat.prime_dvd_prime_iff_eq hp hrp).mp pd ▸ hrmod)
  have z : padicValInt p (rectangleFactor g) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun d => h (d.trans (Int.gcd_dvd_right _ _))
  have eq := congrArg (padicValInt p) (factor_rectangle g)
  rwa [padicValInt.mul (rectangleFactor_pos hg).ne' (rectangleFree_pos hg).ne', z, zero_add] at eq

theorem avoids_rectangle_prime {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} {q : Fin 3 × Fin 3} (hp : p ∈ blockPrimes g q) :
    ¬ (p : ℤ) ∣ rectangleFree g := by
  let : Fact p.Prime := ⟨((mem_blockPrimes hg q p).mp hp).1⟩
  let n := padicValInt p (beyond g)
  have dv : (p : ℤ)^n ∣ beyond g := padicValInt_dvd _
  have le : n ≤ padicValInt p (residual g) :=
    ((padicValInt_dvd_iff _ _).mp (dv.trans (beyond_dvd_residual hg))).resolve_left
      (residual_pos hg).ne'
  have dt : (p : ℤ)^padicValInt p (residual g) ∣ rectanglePart g (residual g) := by
    unfold rectanglePart blockProduct
    exact (Finset.dvd_prod_of_mem (fun r : ℕ => (r : ℤ)^padicValInt r (residual g)) hp).trans
      (Finset.dvd_prod_of_mem (fun s => ∏ r ∈ blockPrimes g s,
        (r : ℤ)^padicValInt r (residual g)) (Finset.mem_univ q))
  have da : (p : ℤ)^n ∣ rectangleFactor g :=
    Int.dvd_coe_gcd dv ((pow_dvd_pow _ le).trans dt)
  intro hd
  have too : (p : ℤ)^(n+1) ∣ beyond g := by
    rw [pow_succ, ← factor_rectangle g]
    exact mul_dvd_mul da hd
  have bad : n+1 ≤ n := ((padicValInt_dvd_iff _ _).mp too).resolve_left (beyond_pos hg).ne'
  omega

theorem split_rowCross_failure {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hs : p % 3 = 1) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (hd : (p : ℤ) ∣ rectangleFree g) :
    (¬ WholeSquareSplitGauge.RowCross p g) ∨
      (¬ WholeSquareSplitGauge.RowCross p (SixGaps.transpose g)) := by
  apply WholeSquareJointValuation.split_rowCross_failure hg hp hs hu
  rw [← factor_rectangle g]
  exact dvd_mul_of_dvd_right hd _

#print axioms factor_rectangle
#print axioms rectangleFree_pos
#print axioms delta_lower
#print axioms gap_lower
#print axioms gap_of_linear_cap
#print axioms valuation_of_not_inert
#print axioms avoids_rectangle_prime
#print axioms split_rowCross_failure

end OMA.SemiMagicCubes.WholeSquareJointRectangleResidual
