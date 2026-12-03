# The complementary rectangle quotient

A marked rectangle gives a point on the genus-two curve `n²w² = n²(r³−1)² + 4m²r³`. Here `m` is the vertical gap, `n` the horizontal gap and `r ∈ (0,1)` the product ratio. The sextic is palindromic, so the curve has two involutions `r ↦ 1/r`, `w ↦ ±w/r³`, and two elliptic quotients. [RectangleQuotient.lean](../lean/RectangleQuotient.lean) uses `E(m,n): Y² = X³ + (3nX + 4nm²)²`. Lean: [ComplementaryQuotient.lean](../lean/ComplementaryQuotient.lean).

## The map (kernel-checked)

With `u = −r` the squared ratio becomes `1 − (m/n)²`. For `A = n² − m²`:

```
E'(m,n): Y² = X³ + (3nX + 4nA)²,   X' = 4Au/(u−1)²,   Y' = 4nAw/(u−1)³     (complementary_map)
```

- `complementary_between`: for `r ∈ (0,1)` and `m² ≠ n²`, `X'` lies strictly between `0` and `m² − n²`, since `X'(m² − n²) = (m² − n²)²·4r/(1+r)²`.
- `of_mark`: every marked point gives such a point (`ComplementaryPoint m n`).
- `grid_point`: every rectangle of a sorted rational grid gives one, because perpendicular gaps of a sorted grid always differ (`vgap_ne_hgap`).
- `scale`: the test depends only on the ratio.

## Not isogenous, but no extra exclusion

`E'` is not isogenous to `E`. On every ratio of the controls below, the conductors or some trace `a_p` differ (PARI `ellglobalred`, `ellap`). So it is the other factor of the Jacobian. It still adds essentially no obstruction:

1. `forced_point`: `E'(m,n)` always contains `Q₀ = (m² − n², ±m(n² − m²))`, the image of the trivial point `r = 1`. `Q₀` sits at the end of the marked interval.
2. The whole marked interval lies on the identity component `E'(ℝ)⁰`. It is the image of the connected set `r ∈ (0,1)`, and it reaches `X' = 0`, the 3-torsion point, which lies in `E'(ℝ)⁰`. Hence so does `Q₀`.
3. If `Q₀` has infinite order, its multiples are dense in `E'(ℝ)⁰ ≅ ℝ/ℤ`. Then rational points lie strictly inside the interval, and the complementary test passes automatically.
4. `Q₀` has finite order for only 2 of the 8770 coprime ratios with `m, n ≤ 120` (PARI `ellorder`):
   - `m/n = 3`: `E'(3,1)` has rank 0 and torsion `ℤ/9` with no point inside `(0, 8)`, so the ratio is excluded. But `E(3,1)` has rank 0 too, and ratio 3 is already excluded by `E` (see `rectangle_quotient.md`).
   - `m/n = 9`: both tests pass on torsion points (`nine_example`): `(108, 1296)` on `E(9,1)`, and `(32, 288)` inside `(0, 80)` on `E'(9,1)`. PARI gives rank 0 for both curves.

Across `m, n ≤ 40`, no ratio with `E` of proven positive rank has `E'` of rank 0.

## The eighteen-curve control

The shape `h = (5, 53)`, `v = (34, 47)` of [NineQuotientControl.lean](../lean/NineQuotientControl.lean) passes all eighteen complementary tests with explicit points strictly inside the interval (`shape18_complementary`). Its `E'` ranks are 1 to 3 (PARI). Two of these curves need `5P + T`, where `P` is the generator and `T` the 3-torsion. So this shape passes all thirty-six quotient tests: `E` and `E'`, in both orientations.

`scaled18_points` and `scaled18_divisors` cover the same shape at scale `7·13·19 = 1729`:

- all thirty-six points, at the actual gaps;
- `7⁴·13²` divides the gap product, as `SixGaps.six_gap_divisor` requires;
- the split primes of the gaps are exactly 7, 13 and 19, so the extra prime `ThirdSplitPrime` requires is present.

The forced split divisors therefore coexist with every quotient point.

## Reproduction (PARI/GP 2.19)

```gp
Ec(m,n)=my(A=n^2-m^2,c=4*n*A); ellinit([0,9*n^2,0,6*n*c,c^2]);
E(m,n)=my(c=4*n*m^2); ellinit([0,9*n^2,0,6*n*c,c^2]);
ellorder(Ec(3,1),[8,-24])      \\ 9: the forced point (m^2-n^2, m(n^2-m^2)) is torsion
ellorder(Ec(5,34),[-1131,-5*1131])   \\ 0: infinite order
[ellrank(Ec(53,47))[1..2], elltors(Ec(53,47))[1]]   \\ [[1,1], 3]
[ellglobalred(E(81,5))[1], ellglobalred(Ec(81,5))[1]]   \\ different conductors
```
