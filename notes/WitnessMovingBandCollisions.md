# R75 exact shape collisions between moving bands

The next four archive grids give eight charts, 351 pairs of distinct
moving starts and 4,212 column words. The positive outputs form
1,385 new bands. With the eight starting bands, the catalogue has
1,393 distinct exact shapes. No shape has a third start.

## Two moving starts

Exclude every array from the saved R73 and R74 manifests, in the same
primitive normalization. Use the first four subsequent distinct archive
arrays, records 27–30, and both of their orientations. Each chart gives
two complete rows and a third mark from the incomplete row on the
common first difference curve $b^3-a^3=H$.

Apply the 32 signed three-mark words with all coefficients nonzero
and total absolute value at most four. Keep distinct positive ordered
pairs that differ from the three original marks. For any two of these
new pairs $(a,b),(d,e)$ with $a<d$, the gap $D=d^3-a^3=e^3-b^3$ is
shared by the two columns. Use the two column pairs as marks on
$t^3-z^3=D$ and apply the twelve signed two-mark words with both
coefficients nonzero and total absolute value at most three. A positive
pair $(z,t)$ with all six roots distinct gives two complete rows.
Sorting each row gives the two ordered triples of the new band.

The primitive row census through height 4000 used this same exact
shape criterion in a height box. R46 completed chords at attached
third-root offsets. R70 built a band from two new rows and tested a
third row inherited from the source rectangle. Here the second gap
varies with the column word, and all generated bands feed a global
join between the eight charts. A third start may come from any band
at a different rational scale.
[Earlier height census](witness_search.md#16-round-10-the-remaining-specializations-streaming-row-classes-a-kernel-box-on-a-twisted-cubic) · [R46 attached offsets](WitnessCubeClassJoin.md) · [R70 construction](WitnessTwoMovingRows.md)

## Exact key and reconstruction

For an ordered root triple $(a,b,c)$ set

$$
d=b^3-a^3,\qquad
\lambda=\frac{c^3-b^3}{d},\qquad
x=\frac{a^3}{d}.
$$

The scan groups by exact $\lambda$ and then by the cube class of $d$.
It uses the necessary residue signature followed by an exact rational
cube test on the ratio of first gaps within each signature bucket.
For a class representative $D$, the positive rational scale is
$(D/d)^{1/3}$ and the new start cube is $Dx$. Distinct values of $x$
give distinct starts in the common scale. Three such starts give
three translated rows with gaps $D$ and $\lambda D$. On a collision
the program reconstructs the nine roots, checks their positivity
and distinctness, and applies the semi-magic permutation with an
exact check of all six sums.

The rank test uses the three shifted rectangle readings from each
new band. A nonzero three-by-three valuation minor at the tested
primes certifies three independent cube classes already on that band.
The exact scan finds such a minor for 90 of the new bands using
the twenty primes from 5 through 79. This classification leaves all
bands in the collision search.
[Shifted class definition](../lean/WholeSquareSixShiftGlobal.lean) · [Exact scan](../evidence/WitnessMovingBandCollisions.scan.jsonl)

Lean verifies membership in the point, band and catalogue generators,
including the retained bands, and checks the exact counts. Equality
of shapes implies equality of their reduced-rational comparison keys.
The checked sort shows that each key occurs in just one band. The
theorem `no_three` rules out three pairwise different
starts from the declared catalogue at one shape, even before imposing
equality of first-gap cube classes.
[Lean certificate](../lean/WitnessMovingBandCollisions.lean)

## Reproduce

Run in the original environment from the shared compute directory with both checkpoint
scans accessible at the indicated paths.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessMovingBandCollisions.py "$1" "$2"' sh /path/to/WitnessOffAxisBandJoin.scan.jsonl /path/to/WitnessMovingGapSlopes.scan.jsonl
bin/slot /usr/bin/timeout -k 5s 170s bin/build-module WitnessMovingBandCollisions
~~~

[Pins, hashes and axiom audit](../evidence/WitnessMovingBandCollisions.kernel.log)
