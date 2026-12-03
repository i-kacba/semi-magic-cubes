import WholeSquareRootPairSieveBridge
import WholeSquareTransversalSumHeight

/-! The small-prime factor and the height budget indexed by large-prime support. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims WholeSquareTransversalSum.Height
open scoped BigOperators

theorem small_part_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^4 < (smallPart g)^3 :=
  small_part_lower hg (height_fortieth hg)

theorem large_part_bound_of_card {g : Grid ℤ} (hg : SortedRootGrid g)
    {k : ℕ} (card : (largePrimes g).card ≤ k) : largePart g ≤ (g 2 2)^(2*k) := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 _ _
  rw [largePart_prime_product hg]
  calc
    _ ≤ ∏ _p ∈ largePrimes g, Z^2 := by
      apply Finset.prod_le_prod (fun p _ => Int.natCast_nonneg p)
      intro p h
      obtain ⟨hp,big,d⟩ := mem_largePrimes h
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨⟨a,r⟩,dr,_⟩ := large_prime_support hg big d
      cases a
      · exact (large_prime_gap_lt_square hp hg big.le r dr).le
      · exact (large_prime_gap_lt_square hp (AxialSearch.transpose_grid hg) big.le r dr).le
    _ = Z^(2*(largePrimes g).card) := by rw [Finset.prod_const,← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)

theorem small_part_height_of_card {g : Grid ℤ} (hg : SortedRootGrid g)
    {k : ℕ} (card : (largePrimes g).card ≤ k) (k6 : k ≤ 6) :
    (g 2 2)^(40-6*k) < (smallPart g)^3 := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 _ _
  have lp : 0 ≤ largePart g := by
    rw [largePart_prime_product hg]
    exact Finset.prod_nonneg (fun p _ => Int.natCast_nonneg p)
  have sp : 0 ≤ smallPart g := by
    unfold smallPart WholeSquareSplitPhase.selectedPart
    exact Finset.prod_nonneg (fun p _ => pow_nonneg (Int.natCast_nonneg p) _)
  have le : (largePart g)^3 ≤ Z^(6*k) := by
    rw [show 6*k = (2*k)*3 by omega, pow_mul]
    exact pow_le_pow_left₀ lp (large_part_bound_of_card hg card) 3
  apply (mul_lt_mul_iff_right₀ (pow_pos zp (6*k))).mp
  calc
    Z^(6*k)*Z^(40-6*k) = Z^40 := by rw [← pow_add,show 6*k+(40-6*k)=40 by omega]
    _ < (SixGaps.gapProduct g)^3 := height_fortieth hg
    _ = (largePart g)^3*(smallPart g)^3 := by rw [← large_small_factor hg,mul_pow]
    _ ≤ Z^(6*k)*(smallPart g)^3 := mul_le_mul_of_nonneg_right le (pow_nonneg sp 3)

theorem small_part_cutoff_of_card {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    {k : ℕ} (card : (largePrimes g).card ≤ k) (k6 : k ≤ 6)
    (h : smallPart g ≤ C*(g 2 2)^(13-2*k)) : g 2 2 < C^3 := by
  let Z := g 2 2
  have hp : 0 < largePart g := by
    rw [largePart_prime_product hg]
    exact Finset.prod_pos (fun p m => by exact_mod_cast (mem_largePrimes m).1.pos)
  have sp : 0 ≤ smallPart g := by
    unfold smallPart WholeSquareSplitPhase.selectedPart
    exact Finset.prod_nonneg (fun p _ => pow_nonneg (Int.natCast_nonneg p) _)
  have cap : 0 ≤ C*Z^(13-2*k) := sp.trans h
  apply thirteenth_cutoff hg
  calc
    _ = largePart g * smallPart g := (large_small_factor hg).symm
    _ ≤ Z^(2*k)*(C*Z^(13-2*k)) :=
      mul_le_mul (large_part_bound_of_card hg card) h sp (pow_nonneg (hg.2.1 2 2).le _)
    _ = C*Z^13 := by
      rw [mul_left_comm,← pow_add,show 2*k+(13-2*k)=13 by omega]

#print axioms small_part_height
#print axioms large_part_bound_of_card
#print axioms small_part_height_of_card
#print axioms small_part_cutoff_of_card

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
