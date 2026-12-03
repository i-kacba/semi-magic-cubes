# Two-arm completion at re-anchored R47 rectangles

The old rectangle-product scan records the `1729` anchor
`(1,9;10,12)` with rank two reported on both curves. It tested
3,980,016 pairs and found zero residue survivors. R50 starts
from the R47 positive strips and moves their newly generated
column into the anchor. The two outer root pairs then vary
independently in finite mixed-double orbits.
[Old scan](../evidence/witness_search_rectangle_product.r4000.jsonl)
· [R47 source](WitnessMixedDoubles.md)
· [R48 transpose](WitnessReverseHole.md)

## Finite scope

For each of the 43 transposed R47 strips, use its two complete
rows. Take the third column together with column 0 or 1,
ordered by the roots in the first row. Write the resulting
anchor as `(a,b;d,e)`. Keep it when the larger reduced denominator
of `b/a` and `e/a` exceeds 23,779,889. Each denominator
divides the pivot root in any positive integral scaling.
The cutoff is the upper endpoint of the old exceptional
rectangle batch. There are 83 eligible anchors, distinct after
division by their respective pivots. The exclusion pertains to
this finite list of labelled charts.
[Earlier rectangle scopes](witness_search.md)
· [Selection and height certificate](../lean/WitnessDoubleArmCertified.lean)

On the bottom curve `i³−h³=b³−a³`, start from the two
marks `(i,h)=(b,a),(e,d)`. On the right curve
`f³−c³=d³−a³`, start from all three columns of the original
two-row strip. Generate both signs of `2P+Q` and `2P−Q` for
each ordered pair of distinct marks. On the right, one mark
must be from the newly generated R47 column. Remove the
original marks, nonpositive pairs and duplicate points on
each arm. R48 kept a fixed pair of complete lines while
moving the remaining line. The R50 test allows the bottom
and right arms of the new anchor to change together. R49 used
a separate finite scope on score profiles.
[Exact scope](../lean/WitnessDoubleArm.lean)
· [R49 scope](WitnessScoreFibres.md)

For the retained right curve, the scan's reduction modulo
181 finds the two original right marks and their sum
outside the subgroup of 39 doubles in the group of 156
points. The gap is odd, so `432D²` has 2-adic order four
and the Mordell curve has no rational 2-torsion. Thus the
two marks generate rank at least two by reduction modulo
doubling. The finite coverage uses the indicated point
operations on every chart and requires no rank assertion.
[Finite-field output](../evidence/WitnessDoubleArm.scan.jsonl)

## Ninth-value join

The completed array is additive precisely when the two arm
differences hold and the last value is `z³=h³+c³−a³`. Join the
residues of `h³` and `c³−a³` against cube residues at
`31,61,73,97,7,13,19,37,43`. A pole passes that prime.
Test the surviving rational sums by exact cube extraction.
Check positivity and distinctness before the standard
permutation, and check all six sums after it if a cube passes.

The 208 bottom points and 381 right points give 920 pairs
in their own charts. Of these, 829 give positive values with
eight distinct roots and a ninth value distinct from their cubes.
There are 62 residue survivors and zero exact ninth roots.
The kernel checks the full finite list. It uses a proved
numerator-residue filter followed by exact cube extraction
and verifies the rational-witness bridge.
[Exact scan](../evidence/WitnessDoubleArm.scan.jsonl)
· [Kernel enumeration](../lean/WitnessDoubleArmCertified.lean)

## A surviving eight-cube control

The retained chart uses the R47 strip whose first row starts
with 74 and 333 and whose third root is
`11891219211/118599407`. It falsifies the sufficiency of all nine
residue tests on this finite two-arm scope. All reductions have
invertible denominators. At 37 even the finer residue
modulo `37⁴` is the cube of `−37`. The rational ninth value
is a noncube. Lean verifies the two orbit memberships, all
eight distinct positive roots, the nine residues and all six sums
of the value array after permutation.
[Exact roots and certificate](../lean/WitnessDoubleArmControl.lean)

## Reproduction

Run from the shared compute directory in the original environment under the
parent lease at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessDoubleArm.kernel.log)

