# The credited gap factor at every prime p ≠ 3

Completes the divisor `M` of [global_descent_determinant.md](global_descent_determinant.md#divisor-from-compatible-roots-of-unity) at all primes `p ≠ 3` with unit roots. Lean: [SplitGapDeterminant.lean](../lean/SplitGapDeterminant.lean), on top of [CompatibleGapDeterminant.lean](../lean/CompatibleGapDeterminant.lean).

Rows `i, k` are *compatible* at `p` when their cube gap `x_k0³ − x_i0³` is divisible by `p` and their root rows are proportional modulo `p` (`RowCompat`); columns likewise. The credited exponent adds `v_p` of the gap of every compatible pair on each axis (`rowCredit`, `colCredit`). For every integer array with `x_ij³ + x_00³ = x_i0³ + x_0j³` and all nine roots prime to `p`,

```
p^(rowCredit + colCredit) | det X        (split_credit).
```

At `p ≡ 2 (mod 3)` every colliding pair is compatible, and this agrees with `inert_credit`.

## Proof

- **Patterns.** Compatibility is symmetric and transitive at unit roots, so each axis has 0, 1 or 3 compatible pairs.
- **Twists.** The ratio `c` of compatible rows satisfies `c³ ≡ 1 (mod p)`. For an inverse `t` of `c` modulo `p`, the Euler power `w = t^{p^{N−1}}` satisfies `w³ ≡ 1 (mod p^N)` and `w ≡ t (mod p)`. Multiplying the row by `w` makes it congruent to its partner, keeps every cube modulo `p^N`, and changes the determinant by a unit (`lift_inverse`).
- **All three pairs on an axis.** After twisting, all rows are congruent. If all columns are compatible too, all nine roots share one residue and `twisted_common_residue_credit` applies. Otherwise `twisted_row_col_credit` (one column pair) or `twisted_row_credit` (none) applies; their `q` hypotheses hold because the twisted rows are congruent units.
- **At most one pair on each axis.** Twist so the credited rows `i, k` and columns `j, l` are congruent, then subtract them (`twisted_pair_credit`).
  - A difference `z − y` of congruent units satisfies `(z − y) q(z,y) ≡ gap (mod p^N)` with `q(z,y) = z² + zy + y²` a unit. So every row difference carries the full row power and every column difference the full column power.
  - At the four shared cells `a, b, c, d`, the identity `m · q(d,c) q(b,a) = (d³ − c³) q(b,a) − (b³ − a³) q(d,c)` holds for the mixed difference `m`. The cube differences equal the column gap modulo `p^N`. Since `q(b,a) − q(d,c)` carries the row power, `m` carries both powers.
  - The row and column operations then extract the product of the two powers.

## Combination

[AllGapDeterminant.lean](../lean/AllGapDeterminant.lean) combines this with the factor at 3 into `M | D` and the `lcm(36, M)` bound ([note](AllGapDeterminant.md)).
