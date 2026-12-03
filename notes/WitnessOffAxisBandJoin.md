# R73 joining complete bands to off-axis cube triples

The join matches one cube gap in 912 placements. Of these, 81 give
nine distinct positive roots before the remaining additivity test.
Every placement fails that last equation. Eleven of the 25 placements
with both axes ordered exhibit shifted cube-class rank at least three
at the tested primes.

## Catalogue and construction

Use the first eighteen distinct primitive records in the fixed-sum
archive, followed by the R69 control and both R70 hole-row controls.
Convert the archived semi-magic placement back to additive coordinates,
sort both axes, clear denominators, remove the common content and
choose the lexicographically first transpose. A zero in the manifest
denotes the hole. The scan records the exact 21 primitive arrays.
[Archive](../evidence/witness_fixed_sum.eight_cube.jsonl) · [R69 control](../evidence/WitnessMovingEdgeTwists.scan.jsonl) · [R70 controls](../evidence/WitnessTwoMovingRows.scan.jsonl)

Take the two complete parallel lines of one source, using either
orientation. Both are positive ordered representations of each of the
same two gaps. From a different source take three positive known roots
in increasing order. The three donor cells must span more than one
row and more than one column. For each of the three coordinate pairs,
compute the scale $s>0$ from the exact cube test
$s^3=D_{\rm band}/D_{\rm donor}$. The trial third line is the entire
scaled donor triple. Its nine entries are cubes by construction. The
chosen gap is already equal on all three lines, leaving one independent
additivity equation.

R57 joins arms at complete matching rectangles and crosses full lines
at a pivot. R48 compares whole catalogue lines and completes a third
root. The off-axis donor triples here use three existing roots from
both axes of the second array, including a third root already known
before the last additive check.
[Earlier rectangle and pivot joins](WitnessCrossAssembly.md) · [Earlier catalogue line join](WitnessReverseHole.md)

## Finite coverage

Each source has two bands and 52 eligible donor triples. There are
$21\cdot20\cdot2\cdot52=43{,}680$ labels before choosing one of the
three coordinate pairs. The scan checks all three choices, rejects
repeated roots and computes the exact remaining defect. Cube-class
signatures screen scales before the exact ratio cube test. Counts are
by placement.

The kernel checks the band and donor membership equivalences directly
from the cell generators. Positive rational scaling preserves
$(b^3-a^3)/(c^3-a^3)$ on each ordered triple. The certificate checks that
the band shape and the off-axis donor shape are unequal for every
distinct pair of source indices. Thus `no_paste` excludes a
match of both gaps at every positive rational scale in the stated
catalogue, including any scale the signature filter might not propose.
[Exact scan and manifest](../evidence/WitnessOffAxisBandJoin.scan.jsonl) · [Lean certificate](../lean/WitnessOffAxisBandJoin.lean)

## Test of the rank-three condition

The first archive band consists of $(72,165,618)$ and $(115,178,619)$.
The off-axis donor triple $(119,378,668)$ comes from archive record 4.
Scaling it by $3/7$ gives $(51,162,2004/7)$. It matches the gap on the
first two columns and has nine positive distinct cubical entries.
The defect on the outside pair of columns is $72827337141/343$.
Under the semi-magic permutation, the first two row sums and the first
two column sums agree. The last row and last column both miss this sum
by that defect.

With the rows ordered, take the three shifted readings $q^3+2$ at the
rectangle indices $(2,1),(0,1),(0,2)$ in the zero-based `lo` and `hi`
ordering. The valuation digits modulo three at primes $5,11,29$ give
the identity matrix. This certifies rank three and excludes a
two-dimensional valuation span for the control. The control tests the
insufficiency of rank three together with one exact shared gap for
the remaining additivity equation.
[Shift-class definition](../lean/WholeSquareSixShiftGlobal.lean) · [Checked control](../lean/WitnessOffAxisBandJoin.lean)

## Reproduce

Run in the original environment from the shared compute directory with the two
source scans accessible at the indicated paths.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessOffAxisBandJoin.py "$1" "$2"' sh /path/to/WitnessMovingEdgeTwists.scan.jsonl /path/to/WitnessTwoMovingRows.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 160s bin/build-module WitnessOffAxisBandJoin
~~~

[Pins, hashes and axiom audit](../evidence/WitnessOffAxisBandJoin.kernel.log)
