import WholeSquareRootPairSieveLargeFactors

/-! Separation of the six-gap product into its large and small prime powers. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims WholeSquareSplitPhase
open scoped BigOperators

def largePrimes (g : Grid ℤ) : Finset ℕ :=
  (SixGaps.gapProduct g).natAbs.primeFactors.filter (fun p => g 2 2 < (p : ℤ))

def smallPrimes (g : Grid ℤ) : Finset ℕ :=
  (SixGaps.gapProduct g).natAbs.primeFactors.filter (fun p => (p : ℤ) ≤ g 2 2)

def largePart (g : Grid ℤ) : ℤ := selectedPart (SixGaps.gapProduct g) (largePrimes g)
def smallPart (g : Grid ℤ) : ℤ := selectedPart (SixGaps.gapProduct g) (smallPrimes g)

theorem large_small_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    largePart g*smallPart g = SixGaps.gapProduct g := by
  let Δ := SixGaps.gapProduct g
  have dp : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  have f := congrArg (fun n : ℕ => (n : ℤ))
    (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr dp.ne'))
  simp only [Nat.cast_prod,Nat.cast_pow,Int.natAbs_of_nonneg dp.le] at f
  unfold largePart smallPart selectedPart largePrimes smallPrimes
  change (∏ p ∈ Δ.natAbs.primeFactors.filter (fun p : ℕ => g 2 2 < (p : ℤ)),
      (p : ℤ)^padicValInt p Δ)*
    (∏ p ∈ Δ.natAbs.primeFactors.filter (fun p : ℕ => (p : ℤ) ≤ g 2 2),
      (p : ℤ)^padicValInt p Δ) = Δ
  simp_rw [← not_lt]
  rw [Finset.prod_filter_mul_prod_filter_not]
  refine (Finset.prod_congr rfl fun p hp => ?_).trans f.symm
  exact congrArg ((p : ℤ)^ ·) (Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)).symm

theorem mem_largePrimes {g : Grid ℤ} {p : ℕ} (h : p ∈ largePrimes g) :
    p.Prime ∧ g 2 2 < (p : ℤ) ∧ (p : ℤ) ∣ SixGaps.gapProduct g := by
  obtain ⟨mem,large⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp mem
  exact ⟨hp,large,Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using d)⟩

theorem largePart_prime_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    largePart g = ∏ p ∈ largePrimes g, (p : ℤ) := by
  unfold largePart selectedPart
  apply Finset.prod_congr rfl
  intro p h
  obtain ⟨hp,big,d⟩ := mem_largePrimes h
  let : Fact p.Prime := ⟨hp⟩
  rw [large_prime_depth_one hg big d,pow_one]

private theorem large_prime_cap {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (h : p ∈ largePrimes g) : (p : ℤ) < (g 2 2)^2 := by
  obtain ⟨hp,big,d⟩ := mem_largePrimes h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨a,r⟩,dr,_⟩ := large_prime_support hg big d
  cases a
  · exact large_prime_gap_lt_square hp hg big.le r dr
  · exact large_prime_gap_lt_square (g := SixGaps.transpose g) hp
      (AxialSearch.transpose_grid hg) big.le r dr

theorem large_part_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    largePart g ≤ (g 2 2)^12 := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 _ _
  have card : (largePrimes g).card ≤ 6 :=
    large_support_card hg _ (fun p h => (mem_largePrimes h).1)
      (fun p h => (mem_largePrimes h).2.1) (fun p h => (mem_largePrimes h).2.2)
  rw [largePart_prime_product hg]
  calc
    _ ≤ ∏ _p ∈ largePrimes g, Z^2 :=
      Finset.prod_le_prod (fun p _ => Int.natCast_nonneg p) (fun p h => (large_prime_cap hg h).le)
    _ = Z^(2*(largePrimes g).card) := by rw [Finset.prod_const,← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)

/-- This bridge takes the fortieth-power height lower bound as input. -/
theorem small_part_lower {g : Grid ℤ} (hg : SortedRootGrid g)
    (height_fortieth : (g 2 2)^40 < (SixGaps.gapProduct g)^3) :
    (g 2 2)^4 < (smallPart g)^3 := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 _ _
  have lp : 0 ≤ largePart g := by
    rw [largePart_prime_product hg]
    exact Finset.prod_nonneg (fun p _ => Int.natCast_nonneg p)
  have sp : 0 ≤ smallPart g := by
    unfold smallPart selectedPart
    exact Finset.prod_nonneg (fun p _ => pow_nonneg (Int.natCast_nonneg p) _)
  have le : (largePart g)^3 ≤ Z^36 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ lp (large_part_bound hg) 3
  apply (mul_lt_mul_iff_right₀ (pow_pos zp 36)).mp
  calc
    Z^36*Z^4 = Z^40 := by ring
    _ < (SixGaps.gapProduct g)^3 := height_fortieth
    _ = (largePart g)^3*(smallPart g)^3 := by rw [← large_small_factor hg,mul_pow]
    _ ≤ Z^36*(smallPart g)^3 := mul_le_mul_of_nonneg_right le (pow_nonneg sp 3)

#print axioms large_small_factor
#print axioms largePart_prime_product
#print axioms large_part_bound
#print axioms small_part_lower

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
