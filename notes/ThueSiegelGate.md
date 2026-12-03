# The Thue–Siegel uniqueness gate on a pair of columns

Status tags: **PROVEN** (Lean, pinned axioms), **LITERATURE** (checked against the cited text), **DERIVED** (hand derivation, not formalized), **OPEN**.

At the common integer scale the hypergeometric uniqueness criteria for `|aY³ − bZ³| ≤ c` fail on every pair of columns. After each column's pair is reduced to a primitive solution, the criteria can hold, but only when the larger column's pair has a common factor of at least 17. That range is not excluded here, and in it Siegel's theorem is a genuine constraint on grids. [Lean](../lean/ThueSiegelGate.lean) · [Pinned audit](../evidence/ThueSiegelGate.kernel.log)

## Setting

Take three rows of the additive reading and one column with roots `x < y < z`. Put `d = y³ − x³` and `h = z³ − y³`. Then

```
(d + h)·y³ − d·z³ = h·x³.                      (column_relation)
```

For a common divisor `g` of `d` and `h` this is `aY³ − bZ³ = c` with `a = (d+h)/g`, `b = d/g`, `c = h·x³/g`, solved by `(Y, Z) = (y, z)`. Every further column on the same two gaps is another solution, with its own `c`.

## The criteria

**LITERATURE.** Akhtari and Bengoechea, Introduction, p. 3: "Siegel showed that the equation `0 < |axⁿ − byⁿ| ≤ c` has at most one primitive solution in positive integers `x` and `y` if `|ab|^{n/2−1} ≥ 4·(n·∏_{p∣n} p^{1/(p−1)})ⁿ·c^{2n−2}`." For `n = 3` this is `ab ≥ 16·729·27·c⁸ = 314928·c⁸`. Siegel's 1937 paper itself was not consulted.

**LITERATURE.** Bennett, Theorem 1.1: if `ab ≠ 0` and `n ≥ 3`, then `|axⁿ − byⁿ| = 1` has at most one solution in positive integers. Bennett's paper does not state Siegel's inequality.

**LITERATURE.** The same introduction records two further criteria. Theorem 1.2 there needs `0 < c < |Disc|^{1/(4(n−1))}/(10ⁿ·n^{n/(4(n−1))})`. For the cubic binomial, with discriminant `−27a²b²`, this gives `ab > 10¹²·c⁴`. Mueller and Schmidt conjectured a bound on the number of primitive solutions when `c ≤ H^{1−s/n−ρ}`, which for a cubic binomial is `c ≤ a^{2/3−ρ}`.

## Common scale

**PROVEN.** Let `x < x'` be the smallest roots of two columns on the same gaps `d` and `h > 0`, with `x ≥ 1`, and let `g ≤ h`. Then

```
3y² + 1 ≤ x'³                                   (column_spacing)
3y² + 1 ≤ h                                     (gap_spacing)
d²·(d + h)² < h³·x'⁹                            (gate_closed)
g·(d + h)² < h³·x'⁹                             (height_gate_closed)
d·(d + h)·g⁶ < 314928·h⁸·x'²⁴                   (siegel_gate_fails)
```

With `c = h·x'³/g`, the third line is `(ab)² < c³`, the fourth is `a² < c³`, and the fifth is the negation of Siegel's hypothesis.

*Proof.* The second column has `y' ≥ y + 1`, so `x'³ − x³ = y'³ − y³ ≥ 3y² + 3y + 1`. The same step on the third row gives `h ≥ 3y² + 3y + 1`. Since `y³ = x³ + d ≥ d + 1`, both `h³` and `x'⁹` are at least `27y⁶ ≥ 27(d² + 1)`. Hence `h³x'⁹ ≥ 729(d² + 1)²` and `h³x'⁹ ≥ 27(d² + 1)h²`, while `d²(d + h)² ≤ 2d⁴ + 2d²h²` and `(d + h)² ≤ 2d² + 2h²`. ∎

So at the common scale no criterion of the shape `ab ≥ κ·c^θ` with `θ ≥ 3/2` and `κ·8^{θ−3/2} ≥ 1` can hold, since `c ≥ x'³ ≥ 8`. This covers Siegel (`θ = 8`) and the discriminant criterion (`θ = 4`). The height criterion `c ≤ a^{2/3}` fails as well.

## Primitive reduction

Siegel's theorem counts primitive solutions, and each column can be reduced separately.

**PROVEN.** If `y = u·Y` and `z = u·Z`, then

```
u³·((d + h)·Y³ − d·Z³) = h·x³.                  (reduced_value)
```

The primitive pair `(Y, Z)` with `u = gcd(y, z)` therefore has value `c_red = h·x³/(g·u³)`.

**DERIVED.** Since `a − b = h/g`, this is `c_red = (a − b)·(x/u)³`. Write `x/u = ξ/υ` in lowest terms. Then `υ³` divides `a − b` and `c_red = ((a − b)/υ³)·ξ³ ≥ ξ³`. Two distinct columns give two distinct primitive pairs, because proportional pairs would have equal `d`.

**PROVEN.** Let `c` be the reduced value of the larger column and `u` the common factor removed there, so `u³·g·c = h·x'³`. If Siegel's hypothesis holds for `c`, written `314928·c⁸·g² ≤ d·(d + h)`, then

```
314928²·c¹³·g < u⁹                              (reduced_gate_needs_factor)
17 ≤ u                                          (reduced_gate_needs_seventeen)
```

The same computation from `height_gate_closed` gives `a² < u⁹·c³`, so the height criterion needs only `u ≥ 2`, and the discriminant criterion needs `u⁹ > 10²⁴·c⁵`. These two corollaries are **DERIVED**.

**PROVEN.** The hypothesis does hold for single columns. The column `(1, 15, 30)` has `d = 3374 = 7·482` and `h = 23625 = 7·3375`, so `(a, b) = (3857, 482)`. Its primitive pair is `(1, 2)` with value `3857 − 8·482 = 1`, and `3857·482 = 1859074 ≥ 314928` (`single_column_gate_open`).

## What is and is not closed

- **Closed.** Pairs of columns whose larger column has `gcd(y', z') ≤ 16`. The hypergeometric criteria give nothing there beyond cube spacing.
- **Closed, by the companion note.** The lower pair of lines, for every single column, and every pair whose larger column has `gcd(x', y', z') ≤ 48`. [PrimitiveColumnGate.md](PrimitiveColumnGate.md) gives the exact primitive form of Siegel's hypothesis for the upper pair and proves that the larger column of a gated pair is `t·(ξ, η, ζ)` with `t > 48ξ⁵`.
- **OPEN.** Pairs in which both columns satisfy the primitive hypothesis and the larger column has such a large common factor. The inequalities do not exclude this range. Where the hypothesis holds for both columns, Siegel's theorem forbids the pair, so it is an additional true restriction on grids. Whether any rational grid meets this range is not decided.
- **OPEN, special case.** Bennett's theorem forbids two columns that both have reduced value 1. A single such column exists, as the example shows.
- The statements concern the diagonal cubic forms on one direction. They say nothing about the simultaneous Pell route, whose Bennett–Rickert gates are treated in [WholeSquareHermitePade.md](WholeSquareHermitePade.md).
- `column_spacing` and `gap_spacing` are the standard cube-spacing bounds already used throughout the project. The comparison with the Thue–Siegel hypotheses and the reduction thresholds are what these two notes add.

No estimate of how many column pairs fall in the open range was made.

## Two further routes, not formalized

**LITERATURE, with the arithmetic checked by hand.** The function-field form of Cartan's truncated second main theorem, for a nondegenerate rational curve of degree `m` in `P⁴` and `q` hyperplanes in general position, gives `Σ_j N⁽⁴⁾(H_j) ≥ (q − 5)·m + 20`. A polynomial family of grids meets each cell hyperplane with multiplicities divisible by 3. Contact of order exactly 3 is not truncated at level 4, so the left side can equal `q·m` and the inequality becomes `5m ≥ 20`. It holds for every nondegenerate curve. Truncation gains only for exponents above `n = 4`, and `q(1 − 4/k) > 5` with `q = 9` needs `k ≥ 10`. The nine cell hyperplanes are also not in general position, which weakens the bound further. The statement of the theorem is quoted from memory.

**DERIVED.** For a line `m + b³ + c³ = S` put `f = (b + ωc)/(b + c)` in `ℚ(ω)`. The cubic Hilbert symbol `(f, S)_π` is trivial at every prime `π ∤ 3S` when `m` is a cube. The algebra `(f, S)₃` on the common-sum surface `X³ + Y³ + Z³ = S·W³` is ramified exactly along `S = 0`, the tenth trope. By Hilbert reciprocity its test at the primes of `3S` equals the cubic Jacobi symbol of `m` modulo the numerator and denominator of `f`. This is a pseudo-cube test for the missing value. It cannot obstruct, by the locally constant pairing near a smooth degenerate point in [WholeSquareBrauerManin.md](WholeSquareBrauerManin.md).

## References

- S. Akhtari and P. Bengoechea, *Representation of integers by sparse binary forms*, [arXiv:1906.03705v3](https://arxiv.org/pdf/1906.03705).
- M. A. Bennett, *Rational approximation to algebraic numbers of small height: the Diophantine equation |axⁿ − byⁿ| = 1*, J. reine angew. Math. 535 (2001), 1–49. [Author's copy](https://personal.math.ubc.ca/~bennett/paper16.pdf)
- C. L. Siegel, *Die Gleichung axⁿ − byⁿ = c*, Math. Ann. 114 (1937), 57–68. Cited through the first reference.
- J. Mueller and W. M. Schmidt, *Thue's equation and a conjecture of Siegel*, Acta Math. 160 (1988), 207–247. Cited through the first reference.
