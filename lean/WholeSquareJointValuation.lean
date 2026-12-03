import WholeSquareJointResidual
import WholeSquareSplitGauge

/-! Primewise valuation and split-prime support of the joint residual. -/
namespace OMA.SemiMagicCubes.WholeSquareJointValuation

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedVandermonde
open WholeSquareCombinedPairResidual WholeSquareJointResidual
open scoped BigOperators

private theorem valuation_gcd {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (Int.gcd a b : ℤ) = min (padicValInt p a) (padicValInt p b) := by
  have hg : (Int.gcd a b : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left b ha).ne'
  have depth {z : ℤ} (hz : z ≠ 0) {n : ℕ} (h : (p : ℤ)^n ∣ z) :
      n ≤ padicValInt p z :=
    ((padicValInt_dvd_iff _ _).mp h).resolve_left hz
  have d : (p : ℤ)^padicValInt p (Int.gcd a b : ℤ) ∣ (Int.gcd a b : ℤ) :=
    padicValInt_dvd _
  apply le_antisymm
  · exact le_min (depth ha (d.trans (Int.gcd_dvd_left _ _)))
      (depth hb (d.trans (Int.gcd_dvd_right _ _)))
  · exact depth hg (Int.dvd_coe_gcd
      ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd a))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd b)))

/-- Subtraction of the three contributions is truncated in `ℕ`. -/
theorem beyond_valuation {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime) :
    padicValInt p (beyond g) = padicValInt p (SixGaps.gapProduct g) -
      (padicValInt p (minor g) + padicValInt p (extracted g) +
        padicValInt p (Matrix.of g).det) := by
  let : Fact p.Prime := ⟨hp⟩
  have hΔ := (ResidualGapProduct.gapProduct_pos hg).ne'
  have hK := (minor_pos_int hg).ne'
  have hL := (extracted_pos hg).ne'
  have hA := (detPart_pos hg).ne'
  have hU := (beyond_pos hg).ne'
  have hR := (residual_pos hg).ne'
  have hD := (RootDeterminant.det_pos_int hg).ne'
  have hW : remaining g ≠ 0 := by
    rw [← det_factor]
    exact mul_ne_zero hA hU
  have hC : captured g ≠ 0 := by
    unfold captured
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (minor g) hΔ).ne'
  have c := valuation_gcd (p := p) hΔ hK
  change padicValInt p (captured g) = _ at c
  have a := valuation_gcd (p := p) hW hD
  change padicValInt p (detPart g) = _ at a
  have r := congrArg (padicValInt p) (residual_factor g)
  have l := congrArg (padicValInt p) (factor hg)
  have u := congrArg (padicValInt p) (det_factor g)
  rw [padicValInt.mul hC hR, c] at r
  rw [padicValInt.mul hL hW] at l
  rw [padicValInt.mul hA hU, a] at u
  omega

private theorem extracted_inert {g : Grid ℤ} (hg : SortedRootGrid g) {q : ℕ}
    (hq : q ∈ extractedPrimes g) : q.Prime ∧ q % 3 = 2 := by
  have line {f : Grid ℤ} (hf : SortedRootGrid f)
      (h : q ∈ WholeSquareLineResidual.axisPrimes f) : q.Prime ∧ q % 3 = 2 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    have hq := (WholeSquareLineContentHeight.mem_columnPrimes hf j q).mp hj
    exact ⟨hq.1, hq.2.1⟩
  have pair {f : Grid ℤ} (hf : SortedRootGrid f)
      (h : q ∈ pairAxisPrimes f) : q.Prime ∧ q % 3 = 2 := by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hr
    have hq := (mem_eligiblePairPrimes hf r j q).mp hj
    exact ⟨hq.1, hq.2.1⟩
  have ht := AxialSearch.transpose_grid hg
  rcases Finset.mem_union.mp hq with hl | hpair
  · exact (Finset.mem_union.mp hl).elim (line hg) (line ht)
  · exact (Finset.mem_union.mp hpair).elim (pair hg) (pair ht)

/-- The pair and line product has zero valuation away from inert primes. -/
theorem extracted_valuation_eq_zero {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hn : p % 3 ≠ 2) : padicValInt p (extracted g) = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro hd
  change (p : ℤ) ∣ ∏ q ∈ extractedPrimes g, (q : ℤ)^padicValInt q (residual g) at hd
  have pp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨q, hq, d⟩ := (pp.dvd_finsetProd_iff _).mp hd
  have d' : p ∣ q := by exact_mod_cast pp.dvd_of_dvd_pow d
  obtain ⟨hprime, hmod⟩ := extracted_inert hg hq
  exact hn ((Nat.prime_dvd_prime_iff_eq hp hprime).mp d' ▸ hmod)

theorem beyond_valuation_split {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hs : p % 3 = 1) :
    padicValInt p (beyond g) = padicValInt p (SixGaps.gapProduct g) -
      (padicValInt p (minor g) + padicValInt p (Matrix.of g).det) := by
  rw [beyond_valuation hg hp, extracted_valuation_eq_zero hg hp (by omega), add_zero]

theorem beyond_avoids_cross {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (hr : WholeSquareSplitGauge.RowCross p g)
    (hc : WholeSquareSplitGauge.RowCross p (SixGaps.transpose g)) :
    ¬ (p : ℤ) ∣ beyond g :=
  beyond_avoids_det_credit hg hp
    (WholeSquareSplitGauge.det_credit_of_cross hp hp3 hg.2.2.2.2 hu hr hc)

/-- A split unit prime in the joint residual has incompatible ratios on at least one axis. -/
theorem split_rowCross_failure {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (hp : p.Prime) (hs : p % 3 = 1) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (hd : (p : ℤ) ∣ beyond g) :
    (¬ WholeSquareSplitGauge.RowCross p g) ∨
      (¬ WholeSquareSplitGauge.RowCross p (SixGaps.transpose g)) := by
  classical
  by_cases hr : WholeSquareSplitGauge.RowCross p g
  · exact Or.inr fun hc => beyond_avoids_cross hg hp (by omega) hu hr hc hd
  · exact Or.inl hr

#print axioms beyond_valuation
#print axioms extracted_valuation_eq_zero
#print axioms beyond_valuation_split
#print axioms beyond_avoids_cross
#print axioms split_rowCross_failure

end OMA.SemiMagicCubes.WholeSquareJointValuation
