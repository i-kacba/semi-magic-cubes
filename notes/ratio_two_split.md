# Two split primes: the rescaled descent for `E(3, k³)`

Lean file: [RatioTwoSplit.lean](../lean/RatioTwoSplit.lean), with log
[ratio_two_split_lean.log](../evidence/ratio_two_split_lean.log).
- Pinned Lean 4.33.1, one low-priority job capped at 6 GB.
- No errors or warnings.
- All 25 printed results use at most `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry` and no `native_decide`.
- Dependencies are the oleans of the clean build recorded in
  [ratio_split_census_lean.log](../evidence/ratio_split_census_lean.log). Their sources are byte-identical.

Survey (PARI, evidence only) and data generator: [ratio_two_split.py](../evidence/ratio_two_split.py), output
in [ratio_two_split.log](../evidence/ratio_two_split.log).

## Outcome for `k = 91` and `k = 364`

Both are excluded, unconditionally.

| `k` | Ratio | Lean |
|---|---|---|
| `91 = 7·13` | `3/753571` and its reciprocal | `no_positivePoint_3_753571`, `grid_3_753571`, `minimal_0_3_753571` |
| `364 = 2²·7·13` | `3/48228544` and its reciprocal | `no_positivePoint_3_48228544`, `grid_3_48228544`, `minimal_0_3_48228544` |

For each value:
- the quotient has no positive point;
- the ratio is impossible in every sorted rational cube grid;
- `0, 3, k³, k³+3` is a minimal non-realizable offset set.

There are no positive quotient points, so there is no counterexample to look for.
- PARI: `k = 91` has rank 0. For `k = 364`, `ellrank` gives only the bound `[0, 2]`, with
  root number `+1`.
- Lean settles both: `E(ℚ) = E[3]`.

## Why the two split primes disappear

`(X, Y) ↦ (X/k², Y/k³)` maps `E(3, k³) : Y² = X³ + (3k³X + 36k³)²` onto
`E' : y² = x³ + (3k²x + 36)²`. This is `Wab (3n) b` with `n = k²`, `b = 36`.
- The unscaled descent has `κ = 8k³(9 − k⁶)`. Its classes from `π₇` and `π₁₃` came only from the
  factor `k³`.
- On `E'` the constant is `κ' = 8(9 − k⁶)`, so 7 and 13 never enter: they are primes of good
  reduction of `E'`. The conductor for `k = 91` is `2·3³·23549·376787`.
- For both values every prime of `9 − k⁶` is `≡ 2 (mod 3)`:
  - `9 − 91⁶ = −2⁶·23549·376787`;
  - `9 − 364⁶ = −17·59·817433·2836973`.

The whole existing descent applies to `(k², 36)` without change:
- `no_point` and its uniform 3-adic termination, since `‖k²‖₃ ≤ 1` and `‖36/9‖₃ = 1`;
- `class_inert`;
- `local3`, since `3 ∤ k²` and `9 ∣ 36`.

## Results (unconditional)

| Lean | Statement |
|---|---|
| `S1_square` | `(S1)` for `(k², 36)` and every `3 ∤ k`, via `delta_val_crit`: `v_p(6k²) + v_p(12/k²) = v_p(6) + v_p(12) ∈ {0, 3}`. |
| `S2_square` | `(S2)` for `(k², 36)` when every prime of `9 − k⁶` is `≡ 2 (mod 3)`. |
| `family_three_square` | For `3 ∤ k` with every prime of `9 − k⁶` `≡ 2 (mod 3)`: `¬ PositivePoint 3 (k³)`. |
| `grid_three_square`, `minimal_three_square` | Grid and minimal-rectangle forms of the family theorem. |
| `square_complete` | For `1 ≤ k ≤ 400`, `3 ∤ k`: `InertSq k ↔ k ∈ squareKs` (40 values). |
| `square_coverage`, `square_partition` | Each of the 267 values has a certificate: a factorization (40), or a prime `≡ 1 (mod 3)` dividing `9 − k⁶` (227). The lists are disjoint. |
| `squareKs_contains` | The 40 values contain the 16 inert members and the 19 single-split members. The new values are `91, 151, 268, 271, 364`. |
| `noPoint_squareMembers`, `grid_squareMembers`, `minimal_squareMembers` | Exclusions for all 40 values. |
| `cube_of_dvd` | If a prime `q` divides `9 − k⁶`, then 3 is a cube mod `q`, because `k³ ≡ ±3`. |
| `test9_fails_of_dvd` | On the 124 census primes: if `q = N(π)` divides some `9 − k⁶`, then `Test9 π` fails. |

`family_three_square` does not restrict the primes of `k`, so it subsumes `family_three_cube`.

Below 400 it also subsumes every `Test9` success:
- In all 19 single-split members, the split prime divides `k`.
- A split prime of `9 − k⁶` always fails the test, because 3 is a cube there.
  - `cube_of_dvd` proves that 3 is a cube for every such prime.
  - The link from this to failing `Test9` is proved only on the 124 census primes
    (`test9_fails_of_dvd`).
  - The general link would need cubic reciprocity, and is not claimed.

## Remaining obstruction

For `k ≤ 400`, the 227 values outside `squareKs` all have a split prime `q ∣ 9 − k⁶`.
- These primes have bad reduction, and 3 is a cube modulo them (`cube_of_dvd`). The 3-adic test
  therefore carries no information.
- Excluding them needs local conditions at `q` itself. Where they fail, the curve has positive
  rank: PARI gives rank 1 for `k = 5, 8, 10, 19, 22, 29, 32, 34, 40`.
- A quotient point alone is neither a square witness nor a proof of realizability. These values
  remain undecided.

Infinitude of the `InertSq` family is not claimed. It needs infinitely many `k` with
`(k³ − 3)(k³ + 3)` free of primes `≡ 1 (mod 3)`, which is open for polynomials of degree above 1.
