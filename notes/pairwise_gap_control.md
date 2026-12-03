# Pairwise cube-difference controls

Lean file: [PairwiseGapControl.lean](../lean/PairwiseGapControl.lean). It imports `CubeProgressions`
for Euler's theorem, uses standard axioms only, and has no `sorry` or `native_decide`
([log](../evidence/pairwise_gap_control_lean.log), pinned Lean 4.33.1). An AP-free control, with tests of
common scales, is in [pairwise_scale_control.md](pairwise_scale_control.md).

## Result

An additive array `v i j = t + a i + b j` has 36 cell pairs, which fall into 24 gap classes: six
axial gaps and 18 mixed gaps `H ± V`. The pairwise test asks whether each nonzero gap, taken
alone, is a difference of two positive rational cubes (`CubeDiff`), with independent endpoints.
Two explicit arrays of nine distinct positive integers pass it for every pair:

| Lean | Cells | Gaps |
|---|---|---|
| `pairwise_control` | `13 (1 + a i + b j)`, `a = (0,1,2)`, `b = (0,7,14)` | `13·{1,2,5,6,7,8,9,12,13,14,15,16}` |
| `pairwise_control2` | `133 (1 + a i + b j)`, `a = (0,1,15)`, `b = (0,5,11)`: `133, 266, 798, 931, 1596, 1729, 2128, 2793, 3591` | 18 values `133·v` |

Each gap has an explicit witness `y³ − x³ = D` with `x, y > 0`, checked by `norm_num`. The
largest has 20-digit terms, for `1995`. So no test using only linear positivity and order plus
independent solubility of each pair can exclude these arrays. Neither array has any rational
cube cells.

## Where they fail: three cells

Any three cells with gaps `g₁, g₂` from a common cell give a scale-invariant test:
`x₃³ − x₁³ = (g₂/g₁)(x₂³ − x₁³)`. That is a plane cubic with the point `(1,1,1)`, whose Jacobian
is `X³ + Y³ = g₁g₂(g₂ − g₁) Z³`. The simplest case is ratio `2`: three cubes in arithmetic
progression, excluded by Euler's theorem. `noCubesInAP` proves it from
`CubeProgressions.rational_cube_progression`.

- In the first control every column is such a progression (`no_cube_column`, unconditional).
- The second avoids progressions in rows and columns, but cells `133, 931, 1729` are one
  (`cell2_ap`, `no_cube_grid2`, unconditional).

Both controls therefore die at the three-cell layer, not the two-cell layer. The pairwise test
is not the right closure. A genuine obstruction has to couple at least three cells.

## Kacper's ratio controls

These are `H = (3, 228)`, `V = (60, 70)` and `H = (1, 13)`, `V = (45, 60)`. They are controls
for the three-cell layer (`E(m, n)`, `m/n = V/H`), and they fail the two-cell layer as given.

- The second has axial gap `1`. `not_cubeDiff_one` proves this is impossible, by Fermat for
  exponent 3.
- The first has axial gap `3`, classically not a sum of two rational cubes (not formalized).
  Its gaps `60`, `168 = 21·2³` and `288 = 36·2³` also lie in classes with root number `+1` and
  no point found.

Rescaling changes the two-cell classes but not the three-cell ones. A control passing both
layers is open.

## Method (script-level, not formalized)

- Membership in `CubeDiff` depends only on the cube class. A class `c` has root number
  `W(c) = −w₃(c) ∏_{p∣c, p≡2 (3)} (−1)`, with `w₃ = −1` iff `c ≡ ±1, ±3 (mod 9)`. This matched
  every class certified here. It was used only to choose targets.
- Requiring 24 independent conditions makes random search hopeless. The search therefore
  restricted to grids whose gaps are all 13- or 19-smooth, then chose a scale class `λ` that
  puts every gap class into a certified set.
- Certified classes came from four sources:
  - a box search of `Y³ ∓ X³` with `X, Y ≤ 4000`;
  - the chord-tangent law, turning points of infinite order into positive differences;
  - a divisor search over `cZ³ = (X+Y)(X²−XY+Y²)` (`pairwise_gap_control_target.py`);
  - a covering search `x + ζy = κ(f + gζ)³` (`pairwise_gap_control_descent.py`). For example
    `(f, g) = (−160, −133)` gives `2660 = (5489443/396162)³ − (318403/396162)³`.
- Among about 6000 19-smooth non-arithmetic configurations, none that is free of three-term
  progressions closed with certified classes. The best one needs `4522` (root number `−1`, not
  found yet) and `5985` (root number `+1`).
- No control with eight genuine cubes was attempted. It would need certifying four gaps of size
  about `6·10¹⁸` from the eight-cube example, which is out of reach without PARI or Sage.
- No full cube grid appeared.
