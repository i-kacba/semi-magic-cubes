# The credited divisor M at all primes

Combines the primewise credits of [global_descent_determinant.md](global_descent_determinant.md#divisor-from-compatible-roots-of-unity) into the note's `M` and the combined bound. Lean: [AllGapDeterminant.lean](../lean/AllGapDeterminant.lean).

For a sorted integer root grid `g` with gap product `Δ` and root determinant `D`:

- `primeCredit p g` is `rowCredit + colCredit` ([SplitGapDeterminant.lean](../lean/SplitGapDeterminant.lean)) when all nine roots are prime to `p`, else `0`.
- `threeCredit g` is the sum of `v₃(L) − 1` (natural subtraction) over the six gaps `L` when all nine roots are prime to 3, else `0`.
- `creditAway g = ∏ p^primeCredit p g` over the primes `p ≠ 3` dividing `Δ`, and `creditProduct g = creditAway g · 3^threeCredit g`. This is the note's `M`.

```
creditAway g ∣ D                                   (creditAway_dvd)
3^threeCredit g ∣ D                                (three_dvd)
creditProduct g ∣ D                                (creditProduct_dvd)
729 · g₀₀¹⁵ · lcm(36, creditProduct g) ≤ 62 · Δ    (credit_bound)
```

`away_bound` is the same inequality with `creditAway g`.

## Proof

- **Away from 3.** At each prime of `Δ` other than 3, `split_credit` gives the factor when the roots are units, and the factor is `1` otherwise. `DeterminantCredit.combine_primes` multiplies the prime powers.
- **At 3.** `ThreeGapDeterminant.sorted_grid_credit` gives the product of the six powers. It is rewritten as one power.
- **Combination.** The away part is a product of powers of primes other than 3, so it is coprime to `3^threeCredit g`. `DeterminantCredit.lcm_bound` gives the inequality.

## Scope

This file adds only the combination. The primewise arguments are in [SplitGapDeterminant.lean](../lean/SplitGapDeterminant.lean), [ThreeGapDeterminant.lean](../lean/ThreeGapDeterminant.lean) and [DeterminantCredit.lean](../lean/DeterminantCredit.lean). Primes dividing a root get no credit.
