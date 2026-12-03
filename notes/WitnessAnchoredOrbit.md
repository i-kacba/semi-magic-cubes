# Anchored secant words on the R44 line catalogue

R45 takes all 59 R44 source profiles `(u,u+1,u+1+r)`.
Each profile is multiplied by the least common multiple of its
three root denominators. For each of the three column pairs
`i<j`, write `(x,y,z)` for the two selected roots and the
remaining root. Start from `(Y,X)=(y,x)` on `Y³−X³=y³−x³`.
[R44 catalogue](WitnessIndependentAxes.md)

The first point is the third intersection with the tangent at
`(y,x)`, followed by the involution `(Y,X)↦(−X,−Y)`. Each
of the next four points comes from the secant between the
previous result and `(y,x)`, followed by the same involution.
Test each result and its involution. If the third intersection
is at infinity or the secant is undefined, the affine scan
stops that word. This prescribes 1,770 signed stage labels.
The residue proof checks all five stage labels even if the
affine scan stops early. Python labels the stages 2 through 6.
Lean indexes the same stages from 0 through 4.

R34–R36 used two rounds of pairwise chords on particular
fixed lines. R39 joined saved pairs at named denominators.
R43–R44 joined existing profiles at their pivots. R45 applies
the fixed word to single catalogue lines, including both systems
and all three column choices. It covers the five prescribed
stages per selected gap, including nonintegral coordinates.

## Forced third root

A compatible translated row containing the lower selected root
`X` must have remaining cube `X³+z³−x³`. In projective
coordinates `[Y:X:C]`, the forced value multiplied by `C³`
is the integer `X³+(z³−x³)C³`. With `C≠0`, a rational cube
would make this integer an integer cube. The same test applies
to the involution with `X` replaced by `−Y`. The homogeneous
formulas allow evaluation modulo each test modulus even when
it divides `C`. The exact affine scan cancels a common gcd
after each operation.
[Projective formulas](../lean/WitnessAnchoredOrbitGeometry.lean)
· [Integer numerator and residue soundness](../lean/WitnessAnchoredOrbit.lean)

Each finite translated row in this scope specifies its source
profile, its selected column pair, its stage and its sign.
`rows_exact` identifies the 59 integral representatives with
the R44 Lean catalogue. `columns_exact` identifies all three
pairs. `all_rejected` checks every signed label against the
22 cube-residue masks. `no_translated_row` excludes a rational
translation even if only its selected lower root is specified.
Thus two new lines for a nine-cell grid cannot arise from this
enumeration.
[Catalogue and masks](../lean/WitnessAnchoredOrbitData.lean)
· [Completeness and exclusion](../lean/WitnessAnchoredOrbitCertified.lean)

The scan reaches 521 signed stages with both selected roots
positive, of which 504 have a positive forced remaining value.
No label passes the residue sieve. No new complete line,
grid join or eight-cell example arises. Later stages and words
from independent generators remain outside this scope.
[Exact scan](../evidence/WitnessAnchoredOrbit.scan.jsonl)

## Reproduction

Run from `src` in the original environment with the shared parent lease. The
Formal Conjectures pin is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
with Lean 4.33.1.

See the [Lean replay instructions](../LEAN.md).

[Pinned kernel, SHA-256 and axioms](../evidence/WitnessAnchoredOrbit.kernel.log)
