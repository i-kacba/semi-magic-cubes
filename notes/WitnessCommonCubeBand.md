# Joining two difference curves at a common cube

The two marked R37 pairs and its rational secant pair
give the two complete columns
`(3,4387/386,59)` and `(22,8859/386,60)`, ordered
by their first-column roots. The second column differs
from the first by the same cube-value shift in every row.
[R37 input](WitnessTwoShiftBand.md)

Let `X,Y,Z` be the positive roots in the third column.
The row differences give two equations

```text
Y³ = X³ + 82878352291/386³
Z³ = Y³ + 11727419512221/386³
```

The curves have the common middle cube `Y³`. For each
`m ∈ {1,2,3,4}`, allow the reduced denominator of every
third-column root to divide `386m`. On this common scale,
exhaust every positive integer representation of
`82878352291·m³` as a difference of cubes by the certified
divisor method. For the upper root `b` in each pair, the
second equation is the exact cube test on
`b³+11727419512221·m³`. This lookup covers all positive
integer points at that middle cube. The scope includes every
possible third-column shift `X³−3³` at the stated scales.
[Exact intersection and scaling](../lean/WitnessCommonCubeBand.lean)

At each of the four scales, the complete first list has
two pairs and both pass the second curve test. The resulting
rational columns are precisely the two existing columns
listed above. Every match therefore repeats all three cells,
and even the first two cells of every trial already occur
among the six fixed roots. The search yields zero witnesses
and zero new eight-cell configurations.
[Exact scan output](../evidence/WitnessCommonCubeBand.scan.jsonl)

`repeats_in_band` states the exclusion directly for
positive rationals with all three reduced denominators
dividing one of the tested scales. The numerator heights
are unrestricted. The four list equalities give the exact
finite enumeration.
[Scales 386 and 772](../lean/WitnessCommonCubeBandFirst.lean)
[Scales 1158 and 1544](../lean/WitnessCommonCubeBandLast.lean)
[Final theorem](../lean/WitnessCommonCubeBandCertified.lean)
[Pin, SHA-256 and axioms](../evidence/WitnessCommonCubeBand.kernel.log)

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).
