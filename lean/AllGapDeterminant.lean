import DeterminantCredit
import SplitGapDeterminant
import ThreeGapDeterminant

/-!
# The credited divisor `M` at all primes

`global_descent_determinant.md` ("Divisor from compatible roots of unity") defines `M` for a
sorted integer root grid with gap product `Δ`: at each prime `p ≠ 3` dividing `Δ` where all nine
roots are units, `p ^ v_p(gap)` for every compatible row and column pair; at `3`, when all nine
roots are units, `3 ^ (v₃(L) − 1)` for each of the six gaps `L` divisible by `3`; nothing at a
prime dividing a root.

* `creditAway g = ∏_{p ∣ Δ, p ≠ 3} p ^ primeCredit p g` (the note's `M` away from `3`) divides
  `det g` (`creditAway_dvd`), by `SplitGap.split_credit` at each prime and
  `DeterminantCredit.combine_primes`; `away_bound` is the gap bound with `lcm(36, creditAway g)`.
* `three_dvd`: `3 ^ threeCredit g ∣ det g`, from `ThreeGapDeterminant.sorted_grid_credit`.
* `creditProduct g = creditAway g · 3 ^ threeCredit g` is the note's `M`; `creditProduct_dvd`
  gives `M ∣ det g` and `credit_bound` the inequality
  `729 · a₀₀¹⁵ · lcm(36, M) ≤ 62 · Δ` (`DeterminantCredit.lcm_bound`).

The original check used the pinned Formal Conjectures environment ending in the modules
`DeterminantCredit SplitGapDeterminant ThreeGapDeterminant AllGapDeterminant`.
-/

namespace OMA.SemiMagicCubes.AllGapDeterminant

open ResearchClaims SplitGap DeterminantCredit

open Classical in
/-- The credited exponent at a prime `p ≠ 3`: the compatible row and column pairs when all nine
roots are prime to `p`, and nothing otherwise. -/
noncomputable def primeCredit (p : ℕ) (g : Grid ℤ) : ℕ :=
  if ∀ i j, ¬ (p : ℤ) ∣ g i j then rowCredit p (Matrix.of g) + colCredit p (Matrix.of g) else 0

open Classical in
/-- The credited exponent at `3`: `v₃(L) − 1` for each of the six gaps `L` (zero unless `9 ∣ L`,
by natural subtraction) when all nine roots are prime to `3`, and nothing otherwise. -/
noncomputable def threeCredit (g : Grid ℤ) : ℕ :=
  if ∀ i j, ¬ (3 : ℤ) ∣ g i j then
    (∑ s, (padicValInt 3 (SixGaps.gap g s) - 1)) +
      ∑ s, (padicValInt 3 (SixGaps.gap (SixGaps.transpose g) s) - 1)
  else 0

/-- The primes dividing `Δ`, except `3`. -/
def awayPrimes (g : Grid ℤ) : Finset ℕ := (SixGaps.gapProduct g).natAbs.primeFactors.erase 3

/-- The note's `M` without its factor at `3`. -/
noncomputable def creditAway (g : Grid ℤ) : ℤ := ∏ p ∈ awayPrimes g, (p : ℤ) ^ primeCredit p g

/-- The note's `M`. -/
noncomputable def creditProduct (g : Grid ℤ) : ℤ := creditAway g * 3 ^ threeCredit g

theorem prime_of_away {g : Grid ℤ} {p : ℕ} (hp : p ∈ awayPrimes g) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)

/-- The credited product at all primes except `3` divides the determinant. -/
theorem creditAway_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    creditAway g ∣ (Matrix.of g).det := by
  unfold creditAway
  refine combine_primes (fun p => primeCredit p g) (fun p hp => prime_of_away hp) ?_
  intro p hp
  have : Fact p.Prime := ⟨prime_of_away hp⟩
  unfold primeCredit
  split_ifs with hu
  · exact split_credit (Finset.ne_of_mem_erase hp)
      (RootDeterminant.additiveCubes_of_sortedRootGrid hg) (by simpa using hu)
  · simp

theorem away_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    729 * g 0 0 ^ 15 * lcm 36 (creditAway g) ≤ 62 * SixGaps.gapProduct g :=
  lcm_bound hg (creditAway_dvd hg)

/-- The credited factor at `3` divides the determinant. -/
theorem three_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (3 : ℤ) ^ threeCredit g ∣ (Matrix.of g).det := by
  unfold threeCredit
  split_ifs with hu
  · have := ThreeGapDeterminant.sorted_grid_credit hg hu
    rwa [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add] at this
  · simp

/-- The note's full credited product `M` divides the determinant. -/
theorem creditProduct_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    creditProduct g ∣ (Matrix.of g).det := by
  unfold creditProduct
  refine IsCoprime.mul_dvd ?_ (creditAway_dvd hg) (three_dvd hg)
  unfold creditAway
  apply IsCoprime.prod_left
  intro p hp
  have hcop : IsCoprime (p : ℤ) 3 := by
    have := ((Nat.coprime_primes (prime_of_away hp) Nat.prime_three).mpr
      (Finset.ne_of_mem_erase hp)).isCoprime
    simpa using this
  exact hcop.pow

theorem credit_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    729 * g 0 0 ^ 15 * lcm 36 (creditProduct g) ≤ 62 * SixGaps.gapProduct g :=
  lcm_bound hg (creditProduct_dvd hg)

#print axioms creditAway_dvd
#print axioms away_bound
#print axioms three_dvd
#print axioms creditProduct_dvd
#print axioms credit_bound

end OMA.SemiMagicCubes.AllGapDeterminant

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) in README import order,
`... DeterminantCredit SplitGapDeterminant ThreeGapDeterminant AllGapDeterminant`: exit 0; the
axiom reports list only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`,
`native_decide` or new axioms.

Proved, for every sorted integer root grid `g` with gap product `Δ` and root determinant `D`:
`creditProduct g ∣ D` and `729 · g₀₀¹⁵ · lcm(36, creditProduct g) ≤ 62 · Δ`, where
`creditProduct g` is the note's `M` (`creditProduct_dvd`, `credit_bound`); also the part away
from `3` alone (`creditAway_dvd`, `away_bound`).  Primes dividing a root get no credit, exactly
as the note defines `M`.
-/
