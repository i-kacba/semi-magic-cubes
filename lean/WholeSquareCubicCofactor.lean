import WholeSquareAspectResidual
import WholeSquareOuterSpanFloor

/-! A height-cubic upper bound for the actual cofactor gives a finite search. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicCofactor

open ResearchClaims WholeSquareMixedVandermonde WholeSquareTwoAgreementResidual
open WholeSquareOuterSpanFloor WholeSquareAspectResidual

theorem pos {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) : 0 < cofactor g S := by
  have rp := residual_pos hg
  have ap : 0 < (Int.gcd (residual g) (multiplier g S) : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (multiplier g S) rp.ne'
  have eq : cofactor g S * (Int.gcd (residual g) (multiplier g S) : ℤ) = residual g :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (rp.trans_eq eq.symm) ap.le

theorem height_lower {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    (g 2 2)^88 < (cofactor g S)^27 := by
  have h := WholeSquareOuterSpanFloor.height_lower hg (pos hg S) (aspect_lower hg hs).le
  apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg (pos hg S).le 27)
  simpa only [← pow_mul] using h

theorem height_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S)
    {C : ℤ} (hc : 0 ≤ C) (cap : cofactor g S ≤ C*(g 2 2)^3) : (g 2 2)^7 < C^27 := by
  have h := WholeSquareOuterSpanFloor.height_cutoff hg (pos hg S) (aspect_lower hg hs).le cap
  apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hc 27)
  simpa only [← pow_mul] using h

theorem finite_of_cubic_cap {C : ℤ} (hc : 1 ≤ C)
    (cap : ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates,
      ∃ S, Eligible g S ∧ cofactor g S ≤ C*(g 2 2)^3) :
    WholeSquarePrimitiveFiniteness.candidates.Finite := by
  have box : {g : Grid ℤ | ∀ i j, g i j ∈ Set.Icc (1:ℤ) (C^4)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply box.subset
  intro g hg i j
  obtain ⟨S,hs,h⟩ := cap g hg
  have cutoff := height_cutoff hg.1 hs (zero_le_one.trans hc) h
  have cap28 : C^27 ≤ (C^4)^7 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hc (by decide)
  have bound := lt_of_pow_lt_pow_left₀ 7 (pow_nonneg (zero_le_one.trans hc) 4) (cutoff.trans_le cap28)
  exact ⟨by have := hg.1.2.1 i j; omega,
    ((hg.1.2.2.1 i).monotone (show j ≤ 2 by omega)).trans
      (((hg.1.2.2.2.1 2).monotone (show i ≤ 2 by omega)).trans bound.le)⟩

#print axioms WholeSquareAspectSteps.directional
#print axioms WholeSquareAspectSteps.aspect_steps
#print axioms WholeSquareAspectResidual.aspect_lower
#print axioms pos
#print axioms height_lower
#print axioms height_cutoff
#print axioms finite_of_cubic_cap

end OMA.SemiMagicCubes.WholeSquareCubicCofactor
