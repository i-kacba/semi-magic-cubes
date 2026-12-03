# R81 simultaneous middle projection on the two adjacent gaps

For each of the four R79 bands, the joint search leaves the two marked
rows and the pair of identity points. The two coefficient diamonds
have 313 words each. Across the four bands this gives 391,876 labelled
pairs before the congruence join.

## Two generators from one middle root

Section 5 of the magic-square-of-squares manuscript freezes four
marks and gives simultaneous tests for two remaining generators.
Here the fixed data are the two known cubical rows of each band.
The two unknowns are points on the left and right adjacent cube
difference curves. If the gaps are $G$ and $J$, solve
$u^3+G=v^3$ and $v'^3+J=w^3$ on their separate Mordell curves
and match $v=v'$.

The four marked pairs are the two left and two right pairs from
the known rows. On each curve take every signed word with
$|n|+|j|\le12$. For a point $(X,Y)$ on the left, its middle
coordinate is $(36G-Y)/(6X)$. On the right the corresponding
coordinate is $(-36J-Y)/(6X)$. A common rational middle must
give the same projective residue at every selected good prime.
The infinity key is used for a nonintegral middle root, even
when the elliptic point has a finite reduction with abscissa zero.
For an integral middle root, its other adjacent root is integral
because their cubes differ by an integral gap. Their difference
is a unit since the gap is a unit. The formula $X=12D/(b-a)$
then forces the elliptic abscissa to be a unit as well.
This gives the compatibility at all relevant reduction cases.

Use the primes that strictly reduce the joined list as the scan
visits the good primes below 252 in ascending order. The four lists
are $(5,11,13,17,19,23)$, $(17,19,23,29)$,
$(5,17,23,29,41)$ and $(13,17,19,23,29)$.
The kernel checks the good primes and the complete intersection
of both signature lists. Its reduction theorem connects these
computed keys to points in the actual rational groups. The exact
lift of a pair of finite survivors repeats the middle root of one
of the known rows. The exact scan also performs the full check
of positivity, nine distinct cube roots and six equal sums on
every eligible affine match.
[Band inputs](WitnessSynchronizedBandShift.md) · [Finite join](../lean/WitnessAdjacentMordellJoin.lean) · [Reduction and exclusion](../lean/WitnessAdjacentMordellBridge.lean)

R38 tested one gap and then a cube at a fixed common scale.
R39 joined two adjacent-gap rosters after generating specific
denominators. R80 used the outer gap and imposed the middle
cubeness as a local test on one word. Here both adjacent-gap
points vary, and the congruence join requires the two physical
middle coordinates to agree before any exact lift. The two
coefficient bounds define the scope, with arbitrary denominators
for the rational points they generate.
[R38](WitnessCommonCubeBand.md) · [R39](WitnessComplementaryGapKeys.md) · [R80](WitnessDriftMordellSearch.md)

## Numerical control

On the first band take $P_L-2Q_L$ and $P_R+Q_R$.
Both adjacent pairs are positive and solve their respective
exact gap equations. Their middle keys agree modulo 5 and 11.
Modulo 13 the left middle is the finite residue 9 and the right
middle has denominator divisible by 13. This is a joint obstruction
after satisfying both gap equations.
[Exact scan and control](../evidence/WitnessAdjacentMordellJoin.scan.jsonl)

## Reproduce

From the shared compute directory in the original environment with the R79
checkpoint at the indicated path.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessAdjacentMordellJoin.py "$1"' sh /path/to/WitnessSynchronizedBandShift.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessAdjacentMordellJoin WitnessAdjacentMordellBridge
~~~

[Pins, SHA-256 and axiom audit](../evidence/WitnessAdjacentMordellJoin.kernel.log)
