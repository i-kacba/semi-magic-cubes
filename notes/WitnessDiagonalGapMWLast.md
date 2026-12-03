# R69 witness search

Fifteen good reductions close the marked subgroup on the diagonal-gap fiber
$h=35/79$. A second construction with a moving gap gives 21 positive
eight-root trials from 288 labels. All 21 forced ninth values are noncubes.

## Diagonal-gap fiber

Use the R68 marks $P=(25/6,3935/158)$,
$Q=(2245492/391875,10135677773/257984375)$ and
$T=(h^2/(1-h^2),0)$. For each good prime, compute both exact periods
$m_p=\operatorname{ord}(\bar P)$ and $n_p=\operatorname{ord}(\bar Q)$.
For each $\epsilon\in\{0,1\}$ test the signed ninth polynomial on the
complete table of $[n]\bar P+[j]\bar Q+\epsilon\bar T$, including the
value at infinity. Intersect the actual admissible residue pairs by CRT.

The discovery scan found 39 usable places among split primes below 3500.
The fifteen selected places are 7, 331, 211, 751, 31, 277, 61, 1399, 1429,
997, 349, 67, 43, 397 and 757. The intersections after 397 and 757 have
class counts $(12,0)$ and $(0,0)$ on the two torsion labels. The terminal
periods are $(7200,16800)$. The certificate verifies good-place conditions,
the exact finite periods and the complete intersection. Its conclusion
`no_marked_word` quantifies over both signed integer coefficients and
both torsion labels. With the classical reduction bridge below, this
excludes all positive witness lifts in $\langle P,Q,T\rangle$. Points
outside that subgroup remain open.
[Lean certificate](../lean/WitnessDiagonalGapMWLast.lean) · [CRT scan](../evidence/WitnessDiagonalGapMWLast.scan.jsonl)

## Moving the second gap

Take the first rectangle remaining at the twisted-cubic search checkpoint,
$\left(\begin{smallmatrix}262745&857387\\943363&1132285\end{smallmatrix}\right)$.
Its two rows mark points on the twist for their common horizontal cube gap.
For each pair of signed coefficients with both entries nonzero and
$\ell_1$ height at most 3, combine those points and decode a third row.
Choose either original row as the pivot. If it is $(r,s)$, the other row is
$(k,l)$ and the new row is $(g,h)$, the pairs $(r,g)$ and $(s,h)$ now mark
a twist for the gap $g^3-r^3=h^3-s^3$. This gap depends on the first word.
Apply the same coefficient domain on this second twist and decode $(v,w)$.

The additive placement is

~~~text
 r^3   s^3   v^3
 k^3   l^3    W
 g^3   h^3   w^3
~~~

Here $W=v^3+k^3-r^3$. The twelve first words, two pivots and twelve
second words give 288 labels. Exact rational arithmetic gives 267
nonpositive trials and 21 with eight positive distinct roots and a
positive ninth value distinct from their cubes. The scan verifies all
six equal sums after permutation and tests the reduced numerator and
denominator of $W$ for exact cubeness on all 21 trials. Lean proves
completeness of the word labels, checks the count and proves
`no_completion` for every positive trial in this domain.
[Search checkpoint](witness_search.md#16-round-10-the-remaining-specializations-streaming-row-classes-a-kernel-box-on-a-twisted-cubic) · [Lean certificate](../lean/WitnessMovingEdgeTwists.lean) · [Exact scan](../evidence/WitnessMovingEdgeTwists.scan.jsonl)

The control with first word $(-1,2)$, first pivot and second word $(-2,-1)$
tests whether the first six cube tests can pass outside the three closed
diagonal ratios. It passes 7, 9, 13, 19, 31 and 37 and fails at 43.
Each of its five fully marked rectangles in this additive placement has a
different absolute diagonal-gap ratio from $9/11$, $85/101$ and $35/79$.
Lean verifies these comparisons, the eight positive distinct roots, the
noncube and all six sums of the permuted grid with the forced value $W$.
The exact roots, $W$ and common sum are in the scan.

## Good reduction and verification

On the moving gap curves $y^2=x^3-432D^2$, `gapReduction` instantiates
the full reduction homomorphism at primes outside 2 and 3 where $D$ is
a residue unit. `reduce_gap_word` gives the resulting identity for
arbitrary signed words. In the earlier nonmonic diagonal-gap chart, the
additional Lean lemmas give the vertical-pole criterion, tangent slope
reduction when the tangent denominator is a unit, the identity and
opposite-point branches, and normalization of a nonintegral abscissa to
the projective point at infinity. The subgroup interpretation of the CRT
certificate uses classical good reduction for arbitrary sums on that
nonmonic chart, in particular when an input reduces to infinity.
[Reduction lemmas](../lean/WitnessMovingEdgeReduction.lean)

From the shared compute directory in the original environment, with the three sources
and both scripts in `src`, run

~~~sh
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessDiagonalGapMWLast WitnessMovingEdgeTwists WitnessMovingEdgeReduction
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessDiagonalGapMWLast.py && python3 -B WitnessMovingEdgeTwists.py'
~~~

The combined audit imports all three modules and prints the axioms of
25 declarations. The outputs contain only `propext`, `Classical.choice`
and `Quot.sound`. Both scans reproduce the saved outputs byte for byte.
[Pins, hashes and axiom audit](../evidence/WitnessDiagonalGapMWLast.kernel.log)
