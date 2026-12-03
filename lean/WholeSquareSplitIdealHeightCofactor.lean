import WholeSquareSplitIdealHeight
import WholeSquareRamifiedCofactorTransverse

/-! The Eisenstein congruence for the actual cofactor supported at split primes. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitIdealHeight

open ResearchClaims WholeSquareRamifiedCofactor WholeSquareTwoAgreementResidual
open RectangleQuotientRankDual
open scoped BigOperators

theorem split_cofactor_orientation {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    ∃ u : ZMod (splitCofactor g S).natAbs, u^2+u+1 = 0 := by
  let P := (splitCofactor g S).natAbs
  have pos := split_pos hg S
  have pne : P ≠ 0 := Int.natAbs_ne_zero.mpr pos.ne'
  have prime (p : ℕ) (h : p ∈ P.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors h
  have split (p : ℕ) (h : p ∈ P.primeFactors) : p % 3 = 1 := by
    apply split_support hg S (prime p h)
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using (Nat.mem_primeFactors.mp h).2.1
  let R (n : ℕ) : Prop := ∃ u : ZMod n, u^2+u+1 = 0
  have h : R (∏ p ∈ P.primeFactors, p^(P.factorization p)) :=
    split_root_product P.primeFactors P.factorization prime split
  exact (congrArg R (Nat.prod_primeFactors_pow_factorization pne)).mpr h

theorem split_cofactor_norm_minimum {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (u : ZMod (splitCofactor g S).natAbs) (hu : u^2+u+1 = 0) :
    (∃ x : ℤ × ℤ, ev u x = 0 ∧ znorm x = splitCofactor g S) ∧
      ∀ x : ℤ × ℤ, x ≠ (0,0) → ev u x = 0 → splitCofactor g S ≤ znorm x := by
  have pos := split_pos hg S
  have m := exact_norm_minimum
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr pos.ne')) u hu
  simpa only [Int.natAbs_of_nonneg pos.le] using m

theorem split_cutoff_of_coordinates {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    (u : ZMod (splitCofactor g S).natAbs) (hu : u^2+u+1 = 0)
    {x : ℤ × ℤ} (hx : x ≠ (0,0)) (hr : ev u x = 0) {H C : ℤ}
    (ha : |x.1| ≤ H) (hb : |x.2| ≤ H) (cap : H^4 ≤ C*(g 2 2)^7) :
    g 2 2 < (2048*(3:ℤ)^81)^2*(9*C)^9 := by
  apply split_cutoff_of_seven_halves hg prim hs
  have h := cap_of_coordinate_height hu hx hr ha hb cap
  simpa only [Int.natAbs_of_nonneg (split_pos hg S).le] using h

#print axioms split_cofactor_orientation
#print axioms split_cofactor_norm_minimum
#print axioms split_cutoff_of_coordinates

end OMA.SemiMagicCubes.WholeSquareSplitIdealHeight
