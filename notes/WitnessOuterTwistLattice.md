# R89 larger outer twists of the R88 tables

The larger outer gaps of the new R88 tables give 19 distinct
normalized bands. Two admit catalogue donors outside the subgroup
of their two outer marks. All eight eligible donor tests fail the
adjacent cube equation. Exact halving gives a larger subgroup on
each band. The 74 further word labels give twelve positive trials
and no completion. On the second band three good places exclude
the entire odd half coset at arbitrary coefficient height.
[Outer donors](../evidence/WitnessOuterTwistPoints.scan.jsonl) · [Lean finite scope](../lean/WitnessOuterTwistLattice.lean)

## Choosing the twist

Regenerate the 23 eligible R88 trial labels whose eight-root
supports were absent from the source catalogues. For each of the
two axes, sort the two complete triples along that axis. Both
give the same outer gap between the first and last cubes. Choose
the larger of the two outer gaps, using the original orientation
in a tie. Deduplicate the resulting bands by primitive common
root scaling.

Index all pairs of known roots in the 4,315-row archive and in
the 48 regenerated R84 tables. A donor pair is rescaled only
when the ratio of its cube gap to the selected outer gap is an
exact rational cube. Two bands have extra representations.
On each, four new positive pairs yield a complete six-sum table
of nine distinct positive values after the middle value is forced.
Reduction modulo 47 proves that each pair lies outside the
subgroup of the two marked outer pairs. Lean checks the reduction
and the rational cube rejection for those eight pairs.
[Source construction](WitnessTranslatedHalfSecants.md)

## Halving and the adjacent equation

The two useful twists rescale to the same gap
$D=12523828672$. Write $A,B,C$ for the points decoded as
$(708,2344),(2354,2946),(3812,4080)$ on this curve. The marked
pairs are $(A,2C)$ and $(2B,A)$ respectively. The four catalogue
donors on each band are $2B-C,B,C,2C-B$. The preimage of
$A+B+C$ under doubling is $A$, and Lean checks $A=B+C$
directly. Thus the new points enlarge the marked subgroups
within this two-generator group.

If $J$ is the first adjacent gap, a point decoded as $(u,v)$
on the outer curve forces the middle cube $u^3+J$. Testing
this value exactly matches the first coordinate of the adjacent
pair and tests both gaps. On the first band take $B+nA+jC$ for
odd $j$ and $A+nA+jC$ for any $j$. On the second take
$C+nA+jB$ for odd $j$ and $A+nA+jB$ for any $j$.
In each case use $|n|+|j|\le3$. The four finite sets have
12, 25, 12 and 25 labels and respectively 2, 5, 1 and 4
positive distinct-value trials. For example $C+A-B=2C$
on the second band. It satisfies both outer cube constraints,
and its middle value is a noncube.
[Halving discovery](../evidence/WitnessOuterTwistHalves.scan.jsonl) · [Exact lattice scan](../evidence/WitnessOuterTwistLattice.scan.jsonl)

## Complete odd coset on the second band

The point $B$ gives the odd coset $B+\langle 2B,A\rangle$.
The good primes $109,157,433$ have period pairs $(3,2)$,
$(6,12)$ and $(18,9)$ respectively for $(2B,A)$.
The intersection has full periods $(18,36)$ and is empty.
For affine Weierstrass coordinates $(X,Y)$, cubeness of
$u^3+J$ implies that $(-Y-36D)^3+216JX^3$ is a cube
at every place with integral $X$. The filter accepts the pole
case. Lean checks this implication, the reduction of all signed
words and the empty periodic intersection. There is no
denominator or word-height bound in this coset theorem.

The same exploratory computation on the first band's
$B+\langle A,2C\rangle$ coset gives an empty intersection with
17 places. The Lean coset theorem is for the second band.
[Period scans](../evidence/WitnessOuterTwistCosets.scan.jsonl) · [Lean odd coset](../lean/WitnessOuterTwistOddCoset.lean) · [Pins, SHA-256 and axioms](../evidence/WitnessOuterTwistLattice.kernel.log)

## Reproduce

in the original environment, run from the shared compute directory with `r75`,
`r79` and `r76` set to the absolute paths of the input checkpoints.
Pass the saved stdout of each stage to the next by its absolute path.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessOuterTwistPoints.py "$1" "$2" "$3"' sh "$r75" "$r79" "$r76"
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessOuterTwistCosets.py "$1"' sh "$outer_scan"
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessOuterTwistHalves.py "$1"' sh "$coset_scan"
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessOuterTwistLattice.py "$1"' sh "$coset_scan"
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessOuterTwistLattice WitnessOuterTwistOddCoset
~~~
