# R72 search with a varying fourth weighted representation

The five weighted curves give 134 distinct roster entries counted by
curve, including 62 positive choices for the fourth point. None has
three lower positive representations in one difference cube class.

## Search criterion and inputs

On $a^3+\lambda b^3=S$, choose a positive fourth point $(u,v)$ and
consider lower positive points $(a_i,b_i)$ with $a_i<u$. Put
$D_i=u^3-a_i^3$. For three distinct representations in one cube class,
take positive rational $c_i$ with $c_i^3=D_0/D_i$. The three columns
with roots $(a_i c_i/u,c_i,b_i c_i/v)$ then share the vertical cube
gaps $D_0/u^3$ and $D_0/(\lambda v^3)$. The search reconstructs this
array on a triple match, tests all nine roots for positivity and
distinctness, and checks all six sums after the semi-magic permutation.

The first input uses the six orientations of the three taxicab
representations of 87539319. The other four derive from archived
six-root strips. The two triples $(x,y,z)$ and $(a,b,c)$ have common
positive adjacent differences $H=y^3-x^3=b^3-a^3$ and
$L=z^3-y^3=c^3-b^3$. Take $\lambda=H/L$, $S=1+\lambda$ and marks
$(1,1),(x/y,z/y),(a/b,c/b)$. This plants a known pair in one class at
the fourth point $(1,1)$, then allows the fourth point and the two
known marks to vary within the generated roster.

The strips are the two complete columns and the two complete rows
of the published example, the complete columns of its secant variant,
and the two complete rows of the first archived pencil example.
The earlier fixed-sum catalogue joins unweighted integral
representations. R46 joins equal difference classes across archived
rows. R70–R71 use a moving column gap on other pencil rectangles.
Here the catalogue supplies seeds for weighted affine chords. The
bucket uses the differences from each possible fourth point on the
same weighted curve.
[Fourth-mark construction](../lean/WholeSquareFourthDiagonalPoint.lean) · [Earlier fixed-sum catalogue](witness_search.md#17-fixed-common-sums-in-the-original-square-integral-crossing-completions-round-11) · [Published strips](../evidence/WitnessRationalSupport.py) · [Archived pencil input](../evidence/witness_search_eight_cube_examples.jsonl) · [Class join](WitnessCubeClassJoin.md)

## Exact scope and result

The first round takes the affine third intersection of each pair
of initial marks, including tangents. Keep the initial marks and
remove duplicates. The second round takes every chord from an initial
mark to a first-round entry and again keeps the existing entries.
When the direction makes the leading cubic coefficient zero, the
third intersection is at infinity and adds no affine entry.
Every positive entry of the final roster serves as a fourth point.

The filter sends a positive rational difference $d$ to the integer
$d_{\rm num}d_{\rm den}^2=d\,d_{\rm den}^3$. The signature records
the valuation modulo three and the cubic character of the unit part
at 7, 13, 19, 31, 37, 43, 61, 67, 73 and 79. Equal cube classes must
have equal signatures. No bucket exceeds two entries. There are four
two-entry buckets, exactly the four planted pairs, and their cube-class
equalities pass the exact rational cube test. The 87539319 curve
has only singleton buckets. The experiment retains no partial grid.
[Exact scan](../evidence/WitnessFourthWeightedMark.scan.jsonl)

Lean proves the two-stage membership criterion, preservation of the
weighted cubic, the class-signature implication and the complete
bucket bound. The theorem `no_fourth` excludes every choice of four
points in the stated positive roster with three distinct lower
representations in a common class. The certificate concerns the five
listed curves and the two specified chord rounds.
[Lean certificate](../lean/WitnessFourthWeightedMark.lean)

## Reproduce

With the script and Lean source in `src` in the original environment,
run from the shared compute directory.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessFourthWeightedMark.py'
bin/slot /usr/bin/timeout -k 5s 160s bin/build-module WitnessFourthWeightedMark
~~~

[Pins, hashes and axiom audit](../evidence/WitnessFourthWeightedMark.kernel.log)
