# The residual Δ/M

Turns the credited divisor `M` of [AllGapDeterminant.md](AllGapDeterminant.md) into a disproof criterion. Lean: [ResidualGapProduct.lean](../lean/ResidualGapProduct.lean), with the height bound of [RootHeightCredit.lean](../lean/RootHeightCredit.lean).

## Factorization

For a sorted integer root grid with gap product `Δ` and least root `a`, `Δ = M · R` (`gapProduct_eq`), where

```
R = ∏_{p | Δ, p ≠ 3} p^(v_p(Δ) − primeCredit p) · 3^(v_3(Δ) − threeCredit).
```

So `M | Δ`, and `R = Δ / M` is a positive integer (`residual_eq_div`, `residual_pos`). The residual exponents are:

| prime | roots | residual exponent | Lean |
|---|---|---|---|
| `p ≡ 2 (mod 3)` | all prime to `p` | `0`; every colliding pair is compatible with ratio 1 | `inert_residual_exp`, `inert_compat` |
| `p ≡ 1 (mod 3)` | all prime to `p` | sum of `v_p(gap)` over the incompatible pairs | `residual_exp_unit` |
| `p ≠ 3` | some root divisible by `p` | `v_p(Δ)` | `residual_exp_nonunit` |
| `3` | all prime to 3 | number of the six gaps divisible by 3, at most 6 | `residual_exp_three` |
| `3` | some root divisible by 3 | `v_3(Δ)` | `residual_exp_three_nonunit` |

## Lower bounds

```
26244 · a^15 ≤ 62 · gcd(36, M) · R      (residual_lower_gcd)
  729 · a^15 ≤ 62 · R                    (residual_lower)
   5 · 10^25 < R                         (residual_height, from RootHeightCredit.uniform_residual_bound)
5 · 10^25 < 729 · R_away                 (awayResidual_lower, all roots prime to 3)
```

`R_away` is the factor of `R` away from 3.

## Excluded branch

Two hypotheses define the branch:

- `RootsPrimeToGaps`: every prime of `Δ` is prime to all nine roots.
- `SplitCompatible`: at every prime `p ≡ 1 (mod 3)` of `Δ`, every colliding row pair and column pair is compatible.

Under them `R = 3^e` with `e ≤ 6`, hence `Δ ≤ 729 M` (`branch_bound`). This contradicts `RootHeightCredit.residual_exceeds_729`, so no sorted grid satisfies both (`branch_excluded`). The least root does not matter; `a = 1` is included.

In particular, a grid whose roots are all prime to 3 has `R_away > 5 · 10^25 / 729`. `R_away` collects only two kinds of contribution:

- the full `p`-part of `Δ` at primes `p ≠ 3` dividing a root;
- the valuations of incompatible colliding pairs at split primes.

## What the gaps alone decide

- At 3, with roots prime to 3, the residual exponent is a count of gaps divisible by 3. It is read from the gaps.
- At `p ≡ 2 (mod 3)`, compatibility is automatic. Only the unit hypothesis remains. `DeterminantCredit.units_of_shallow_axis` derives it from the gaps when all three offsets along an axis agree modulo `p` and one gap survives modulo `p³`.
- At `p ≡ 1 (mod 3)`, compatibility is proportionality of root rows modulo `p`. The gaps fix only cube residues, and the ratio of two colliding roots is a cube root of unity that they do not determine. Checking `SplitCompatible` needs the roots modulo `p`.
