# Cross assembly from the 48 R56 eight-cube grids

Reconstruct the 48 positive R56 eight-cell grids from the twelve
conic choices and the two chord stages. The comparison catalogue
contains the 68 R46 eight-cell inputs, the 43 R47 trials recovered
by the R48 source reader, and the six R55 eight-cell grids. The
canonicalization orders each additive axis, divides the roots by
the least known root, and takes the smaller of the two transposes.
The 117 archive grids and 48 R56 grids are distinct in that
normalization.
[Two-step source](WitnessRelaxedSteps.md) · [R46 inputs](WitnessCubeClassJoin.md)
· [R47 source reader](../evidence/WitnessReverseHole.py) · [R55 inputs](WitnessFixedStepTriples.md)

## Assembly at a complete rectangle

For each grid take every two rows and two columns avoiding the
hole. There are five complete rectangles per grid. Order the
axes, divide the four roots by the least root of the rectangle,
and transpose when necessary to put the smaller off-diagonal root
first. Record the third row arm and third column arm when their
two roots are known. A complete two-by-three band is read in its
short-by-long orientation and divided by its least root.

The prior catalogue has 432 rectangle keys and 183 band keys.
The R56 grids have 132 rectangle keys and 60 band keys. The two
intersections are empty. Within R56, at the same rectangle take a
row arm from one source and a column arm from a different source.
In the scale where the shared pivot is one, the forced value is
$r^3+c^3-1$ for the roots at the beginnings of those arms.
There are 120 directed joins. They recover 48 input grids, with
72 repeated recoveries. Each recovered ninth value is already
one of the R56 noncubes.
[Normalization and coverage](../lean/WitnessCrossAssembly.lean)
· [Exact replay scope](../lean/WitnessCrossAssemblyCertified.lean)

## Assembly at a single pivot

Within each of the six kept-step-pair and weight combinations,
take every complete line of the grids from either endpoint.
Divide each line by its least root and remove repeated pairs of
remaining roots. Cross every key from the $3P$ side with every
key from the $5P$ side in the same combination. This retains
only a common pivot, allowing distinct complete axes from
different sources. The other four values are $a_i^3+b_j^3-1$,
where $a_i,b_j$ range over the two nonpivot roots of the axes.

All 648 pairs give nine distinct positive values. Exactly five
values per pair are cubes. The four others fail cubeness
separately. The kernel checks the integer numerator residue
conditions at each of the declared moduli. Since the clearing
denominator for each corner is a cube, a failed residue excludes
a rational cube at that corner at the shared scale.
[Exact scan](../evidence/WitnessCrossAssembly.scan.jsonl) · [Corner exclusion](../lean/WitnessCrossAssemblyCertified.lean)

The Python exporter reconstructs and normalizes the source
grids and records every mark and axis in the finite tables. The
kernel verifies separation of the recorded keys and exhausts all
compatible directed pairs in those tables. It also checks the
residue encodings of the exact rational axes and tests the full
cross product of the two sides in every recorded group.
[Exporter](../evidence/WitnessCrossAssemblyEmit.py) · [Recorded inputs](../lean/WitnessCrossAssemblyData.lean)

## Reproduction

Run in the existing verification machine compute directory at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` under the parent lease.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessCrossAssembly.kernel.log)
