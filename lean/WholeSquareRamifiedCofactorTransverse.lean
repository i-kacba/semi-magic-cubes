import WholeSquareRamifiedCofactorHeight
import WholeSquareTransverseCofactor

/-! The improved transverse exponent for the cofactor supported only at split primes. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedCofactor

open ResearchClaims WholeSquareTwoAgreementResidual

theorem transverse_height_split {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (g 2 2)^32 < (2048*(3:ℤ)^81)*(splitCofactor g S)^9 := by
  have qp : 0 < (3:ℤ)^9*splitCofactor g S := mul_pos (by decide) (split_pos hg S)
  have low := WholeSquareTransverseCofactor.height_lower_of_aspect hg qp (aspect_lower_split hg prim hs)
  simpa only [mul_pow,← pow_mul,← mul_assoc] using low

theorem split_cutoff_of_seven_halves {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {C : ℤ}
    (cap : (splitCofactor g S)^2 ≤ C*(g 2 2)^7) :
    g 2 2 < (2048*(3:ℤ)^81)^2*C^9 := by
  let Z := g 2 2
  let Q := splitCofactor g S
  let A : ℤ := 2048*3^81
  have hz : 0 < Z := hg.2.1 2 2
  have low : Z^32 < A*Q^9 := transverse_height_split hg prim hs
  apply lt_of_mul_lt_mul_right (a := Z^63) _ (pow_nonneg hz.le 63)
  calc
    Z*Z^63 = (Z^32)^2 := by ring
    _ < (A*Q^9)^2 := pow_lt_pow_left₀ low (by positivity) (by decide)
    _ = A^2*(Q^2)^9 := by ring
    _ ≤ A^2*(C*Z^7)^9 :=
      mul_le_mul_of_nonneg_left ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).monotone cap)
        (sq_nonneg _)
    _ = (A^2*C^9)*Z^63 := by ring

#print axioms transverse_height_split
#print axioms split_cutoff_of_seven_halves

end OMA.SemiMagicCubes.WholeSquareRamifiedCofactor
