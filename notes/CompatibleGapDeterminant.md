# Credited gap factors in the root determinant

Formalizes the divisor `M` of [global_descent_determinant.md](global_descent_determinant.md#divisor-from-compatible-roots-of-unity) at primes `p ≠ 3` with unit roots. Lean: [CompatibleGapDeterminant.lean](../lean/CompatibleGapDeterminant.lean), on top of [RootDeterminantDivisibility.lean](../lean/RootDeterminantDivisibility.lean).

Write `A_i = x_i0³` and `B_j = x_0j³ − x_00³`, so `x_ij³ = A_i + B_j`, and `vdm(a) = (a_1 − a_0)(a_2 − a_0)(a_2 − a_1)`. The row and column gaps are the differences of `A` and of `B`.

## One polynomial in every cell

For every exponent `E`, `vdm(A) · vdm(B)` divides `det((A_i + B_j)^E)` over `ℤ` (`det_power_grid`). The first two Newton row steps use the divided differences of `T^E`. The second differences of `T^E` give the third step. The resulting rows are integer polynomials in `B_j`, and three such polynomials at three nodes give a determinant divisible by `vdm(B)` through coefficientwise divided differences.

If `c x_ij ≡ d (A_i + B_j)^E (mod p^N)` with `c` a `p`-unit, the determinants agree modulo `p^N` up to `c³` and `d³`. So every power `p^v` with `v ≤ N` that divides `vdm(A) vdm(B)` divides `det X` (`credit_of_power`). Two cases supply such an `E`:

- **Inert primes.** For `p ≡ 2 (mod 3)`, 3 is prime to `φ(p^N)`. With `3E ≡ 1 (mod φ(p^N))`, every unit root satisfies `x ≡ (x³)^E = (A_i + B_j)^E`. So `p^{Σ v_p(gaps)}` divides `det X` for all collision patterns at once (`inert_credit`). Gaps prime to `p` contribute nothing, so this exponent is the note's `M` at `p`. It needs no power series and also covers `p = 2`.
- **One common residue.** At any prime `p ≠ 3` with all nine roots congruent to a unit `r`, multiply by an inverse `t` of `r` modulo `p`. Then `t x ∈ 1 + pℤ`, and `u^{p^{N−1}} ≡ 1 (mod p^N)` there. An exponent `E` with `3E ≡ 1 (mod p^{N−1})` gives `t x ≡ t^{3E} (A_i + B_j)^E` (`common_residue_credit`). Twisting rows and columns first by integers `w` with `p^N | w³ − 1`, as for proportional rows at a split prime, gives the same conclusion for `det X` (`twisted_common_residue_credit`).

## Weighted Newton reduction

Over any commutative ring, `(∏_j Q_j) det X = G_1 G_2 (G_1 − G_2) det N` with `Q_j = q(x_0j,x_1j) q(x_0j,x_2j) q(x_1j,x_2j)`, where `q(a,b) = a² + ab + b²` (`row_identity`). When `p` divides no `q`, this credits all row pairs together with one column pair, also after a twist (`row_col_credit`, `twisted_row_col_credit`). This covers split-prime patterns whose roots are not all in one residue class.

## Still open

- Split primes whose rows or columns fall into several residue classes beyond those patterns.
- The factor at 3.
- Combining all primes into `M | D`.
- The Hensel lift that produces the twisting integers.
