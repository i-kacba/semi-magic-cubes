# Determinant credit at inert primes dividing a root

Until now a prime dividing one of the nine roots earned no credit in `M`. This note handles the inert primes `p ≡ 2 (mod 3)`, with no unit hypothesis. Lean: [NonunitGapDeterminant.lean](../lean/NonunitGapDeterminant.lean). Check script: [nonunit_gap_determinant.py](../evidence/nonunit_gap_determinant.py).

## Root differences

At `p ≡ 2 (mod 3)`, `x² + xy + y²` has valuation exactly `2·min(v x, v y)`. For distinct nonzero `x, y` this gives `diff_val`:

```
v(y − x) + 2·min(v x, v y) = v(y³ − x³).
```

In a sorted grid the two roots of a row pair in any column differ by the row gap `L` in cubes. Their difference therefore has valuation `e − 2μ`, where `e = v(L)` and `μ` is the smaller root valuation (`row_diff_dvd`). Since `μ ≤ e/3`, this is at least `fgap e = e − 2⌊e/3⌋ ≥ ⌈e/3⌉`. When one of the two roots is a unit it is all of `e`. Columns behave the same way.

## Determinant bounds

Subtract rows in an order `π`. The determinant valuation is then at least the smallest sum of entry valuations over the six permutation terms (`rows_dvd`; columns through the transpose, `cols_dvd`). This beats the per-row minimum when a nonunit column meets only one of the two differences in a term.

Subtracting both rows and columns gives mixed second differences (`dd_dvd`):

- If the four roots are units, the mixed difference carries `e + e'` (`mixed_dvd`).
- Otherwise it carries the larger of its two first-difference bounds.

`nonunitCredit p g` is the best of these bounds over all orders (`nonunitCredit_dvd`).

Row and column credits do not simply add once roots are nonunits. In exploratory sampling, not part of the check script, `v_p(det)` was below the sum of the per-pair row and column bounds in about a third of nonunit grids. The double-difference bound is the valid combination.

## Improvement over zero credit

Let `p ≡ 2 (mod 3)` divide `Δ` and some root. Then:

- `inertCredit p g = min(nonunitCredit p g, v_p(Δ)) ≥ 1` (`one_le_inertCredit`).
- For every order `π`, it is at least `min(fgap e₁ + fgap e₂, v_p(Δ))`, where `e₁, e₂` are the valuations of the two adjacent row gaps, or of the two adjacent column gaps (`gap_le_inertCredit`).

## Application to the residual

`inertBonus = ∏_{p | Δ, p ≠ 3} p^inertCredit`. It is nontrivial only at inert primes dividing a root.

- `M · inertBonus | D` (`improved_dvd`).
- `inertBonus | Δ/M` (`inertBonus_dvd_residual`).
- `Δ / (M · inertBonus) > 5·10^25`, using `RootHeightCredit.uniform_residual_bound` (`improved_residual`).

At an inert prime dividing a root, the residual exponent falls from `v_p(Δ)` to `v_p(Δ) − inertCredit`.

## Local sharpness

The script samples additive cube grids over `Z/p^60` that have a nonunit root. It keeps only samples where `v(det)` and `v(Δ)` are below the working precision. On each it computes exactly the Lean `nonunitCredit`. In 3000 tries per prime:

| p | grids | credit = v_p(det) | credited / v_p(Δ) |
|---|---|---|---|
| 2 | 837 | 405 | 45% |
| 5 | 1689 | 1461 | 45% |
| 11 | 1939 | 1773 | 44% |

The bound never exceeded `v_p(det)`, and the credit was at least 1 whenever `p | Δ`. These are local p-adic samples, not sorted integer grids. The shares are sample statistics, not theorems.

## Still open

- Primes `p ≡ 1 (mod 3)` dividing a root still earn nothing.
- At inert primes, the credit can fall short of `v_p(det)`. The sampled shortfalls included three colliding rows or columns, which need second divided differences, and whole nonunit rows.
