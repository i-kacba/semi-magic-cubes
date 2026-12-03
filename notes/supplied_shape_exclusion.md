# Elliptic quotients of the supplied shapes

Both tables are excluded for every positive rational base and scale. The four offsets 0, 1, 45, 46 force a point with positive abscissa on E(1,45). The offsets 3, 63, 231, 291 force one on E(19,5). In each case a 3-isogeny descent proves that every rational affine point has abscissa zero. Every triple of offsets in either table is realizable. [First table](../lean/SuppliedFirstDescent.lean) · [Second table](../lean/SuppliedSecondDescent.lean) · [Triple realizations](../lean/SuppliedShapeTriples.lean)

## Kernel-checked reductions

`offset_mark` reads four offsets `o, o+nk, o+mk, o+(m+n)k` of a realization (one positive base, one positive scale) as a marked point `IsMark m n r`.

- **`H = 3, 228, 231`, `V = 60, 70, 130`** (`secondOffsets`). The rectangles with rank-zero quotients are:
  - `3, 63, 231, 291` for `m/n = 19/5`;
  - `60, 63, 130, 133` for `3/70`;
  - `3, 133, 231, 361` for `114/65`.

  `second_excluded`: no marked point at any one of these ratios gives `¬ Realizable secondOffsets` at every positive scale.
- **`H = 1, 13, 14`, `V = 45, 60, 105`** (`firstOffsets`). The ratios are:
  - `1/45` from `0, 1, 45, 46`;
  - `13/60` from `46, 59, 106, 119`;
  - `1/105` from `0, 1, 105, 106`;
  - `13/105` from `1, 14, 106, 119`.

  `first_excluded` gives the same conclusion.
- `second_excluded_of_points` and `first_excluded_of_points` use the stronger hypothesis `¬ PositivePoint m n` instead. Via `mark_point`, that is what a rank-zero proof gives.

## Arithmetic on the quotient curves

The proof for E(1,45) uses translation by the rational 3-torsion point, local conditions at 3 and 5, and a 3-adic tripling bound. The other three ratios listed for the first table also suffice individually if their positive points are excluded. [First descent](supplied_first_descent.md)

PARI (external) gives `ellrank = [0,0]` and `elltors = 3` for all seven curves `Y² = X³ + (3nX + 4nm²)²`, with the torsion at `X = 0`. So every hypothesis holds externally. `E(19,5)` has the smallest conductor:

| curve | conductor | minimal model |
|---|---|---|
| E(19,5) | 538650 = 2·3⁴·5²·7·19 | [1,−1,0,12483,570741] |
| E(1,45) | 3073950 = 2·3⁵·5²·11·23 | [1,−1,0,−6916767,7003418741] |
| E(3,70), E(114,65), E(13,60), E(1,105), E(13,105) | 6.5·10⁸ to 1.1·10¹⁰ | |

The checked descent for 19/5 computes both isogeny images, then uses a strict decrease of the 3-adic valuation of the last Hesse coordinate. [Proof and verification](supplied_second_descent.md)

## Smaller subsets

### Three offsets: every triple is realizable (kernel-checked)

Three offsets `d₁ < d₂ < d₃` force `α a³ + β c³ = γ b³`, with `α = d₃ − d₂`, `β = d₂ − d₁` and `γ = α + β`. Here `a, b, c` are the positive cube roots at `d₁, d₂, d₃`. There are two conventions for the base:

- **Base at offset 0 of the shape** (`Realizable {d₁, d₂, d₃}` as in `ShapeTranslate`). A point needs `0 < a < b`, `0 < c` and `d₁ b³ < d₂ a³`.
- **Base at the lowest selected offset** (`Realizable {0, d₂ − d₁, d₃ − d₁}`). This only needs the point.

The first implies the second (`lowest_base`).

`SuppliedShapeTriples` gives an explicit point in the first, stronger convention for each of the 84 triples. It does this for the second table (`second_triples`), the first table (`first_triples`) and the `shape18` control (`control_triples`). The kernel checks all 252 points with `decide +kernel`.

- The points come from PARI Mordell–Weil generators of each cubic's Jacobian. They were searched in order of canonical height.
- Sizes range from 3 to 20877 digits. The largest is for the first-table triple `46, 105, 106`. That curve has rank 1 and generator height 8.25. The first multiple meeting `d₁ b³ < d₂ a³` is `−62·G`. With the base at `46` instead, `7·G` (239 digits) suffices.
- So the base convention changes the witness size, not existence.

**Correction (`D = 800130`).** This note earlier called the triple `3, 63, 361` the one unresolved curve, because `ellrank` gave `[0, 2]`. It is not unresolved.

- The gaps `298, 60` satisfy `298·60·358 = 8·800130`.
- The identity `x = 4(a²+ab+b²)`, `y = 4(a−b)(2a+b)(a+2b)` (`gap_point`) gives the point `(110284, 32630752)` on `y² = x³ − 432·800130²` (`point_800130`).
- Its double has non-integral abscissa `1531006750566416281/16636968376336` (`double_800130`).
- In lowest terms the gaps are `149, 30`, and `(110284, 32630752)` is the point `G` of [triple_universal.md](triple_universal.md) for that pair. `TripleUniversal.chain` shows that the doublings of `2G` have pairwise distinct abscissae, so `G` has infinite order without Nagell–Lutz. Lean states this in coordinates, not in the group law.
- With that point supplied, `ellrank` gives rank `[2, 2]`.
- Independently of rank, `second_triples` realizes the triple with `(a, b, c) = (359062811, 424267901, 608897228)`.

All 168 triple curves of the two tables have exact PARI rank bounds: 1 (58 curves), 2 (90), 3 (19) or 4 (1). The `shape18` control has rank 1 (26), 2 (38) or 3 (20). So triples do not separate the supplied tables from the control.

**Universal version (kernel-checked).** `TripleUniversal.realizable_iff` proves the result for all rationals `d₁ < d₂ < d₃` of any sign. `Realizable {d₁, d₂, d₃}` holds exactly when `d₁ + d₃ ≠ 2d₂`, and so does the version with the base at `d₁` (`lowest_base_iff`). The proof assumes no torsion classification and no real topology. See [triple_universal.md](triple_universal.md).

The multiples of `K` are impractical as witnesses. With `|n| ≤ 40` they reach 3774 digits and still miss `60, 130, 133`. This is why the tables use full Mordell–Weil generators.

### Four offsets that are not a rectangle: open

This note earlier said that these "give an intersection of two diagonal cubic surfaces, whose elliptic quotients are the four triple curves. All have positive rank". That was an overstatement, and it does not show such subsets are harmless.

- Four offsets give two linear relations among four cubes. This is a complete intersection of two cubic surfaces in `P³`, of genus 10 when smooth, so it has finitely many rational points (Faltings).
- Forgetting one cube maps it (degree 3) onto a triple curve. Positive rank of those images says nothing about its own points.
- Whether some non-rectangle four-offset subset of either table already has no admissible point is untested here.

### Rectangles

These leave the quotients `E(m,n)` and `E'(m,n)` ([complementary_quotient.md](complementary_quotient.md)). The rank-zero ones above have `j ≠ 0` and conductor at least 538650. So they are not isomorphic to the Fermat-cube curve (conductor 27) or the progression curve (conductor 36), for which Lean proofs exist.

## Reproduction (PARI/GP 2.19)

```gp
E(m,n)=my(c=4*n*m^2); ellinit([0,9*n^2,0,6*n*c,c^2]);
[ellrank(E(19,5))[1..2], elltors(E(19,5))[1], ellglobalred(E(19,5))[1]]  \\ [[0,0], 3, 538650]
T(D)=ellinit([0,0,0,0,-432*D^2]);     \\ Jacobian of x^3+y^3=D
ellrank(T(800130))[1..2]              \\ [0, 2] without help
ellrank(T(800130),,[[110284,32630752]])[1..2]   \\ [2, 2] with the gap point
```
