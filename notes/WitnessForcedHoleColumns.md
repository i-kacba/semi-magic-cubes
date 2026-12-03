# R71 witness search with the hole imposed on the column

The exact column construction gives 696 positive, distinct eight-root
trials from 38,016 labels on six new pencil rectangles. All 696 remaining
values are noncubes.

## Column equation

Take the two new rows $(r,s)$ and $(g,h)$ of R70, and select either old
row $(k,l)$ for the third row. Write $D=g^3-r^3$ and $H=k^3-r^3$.
The three roots of a common column $(v,w,u)$ satisfy

$$
w^3-v^3=D,\qquad u^3-v^3=H.
$$

R70 chooses $(v,w)$ on the first twist and tests $u^3=v^3+H$.
R71 chooses $(v,u)$ directly on the second twist using the known marks
$(r,k)$ and $(s,l)$. This forces the old hole to be a cube before the
column is tested. The remaining test becomes $w^3=u^3+g^3-k^3$.
The Lean theorem `projected_column` gives this equivalence for arbitrary
rational entries.
[Exact column identity](../lean/WitnessForcedHoleColumns.lean)

For a fixed triple of distinct row bases, `distinct_gaps` gives
$DH(D-H)\ne0$. The projective equations are
$w^3-v^3=Dt^3$ and $u^3-v^3=Ht^3$. Their gradient columns have pairwise
distinct directions whenever their scalar factors are nonzero. At
least two coordinates are nonzero at every point of the intersection.
The intersection is therefore a smooth complete intersection of two
cubics and has genus ten by adjunction. Riemann–Hurwitz excludes a
nonconstant parametrization from a smooth curve of genus zero or one
for a fixed row triple. This geometric step uses the written argument.
It leaves open rational points of individual fibers and sections with
varying row parameters.
[Geometry of the two-shift curve](three_rational_translates.md#divisor-relations-on-the-genus-ten-curve)

## Finite search

Use the next six primitive rectangles, at positions 364–369 of the
height-8 by height-10 pencil catalogue in the R70 order. Their largest
roots run from 1,295,065 to 1,408,360. They are disjoint from the R69
and R70 anchors. The anchor coordinates and their pencil parameters
come from the existing enumeration. Lean checks the six rectangle
identities and disjointness from the R70 list.
[Catalogue order](WitnessTwoMovingRows.md#anchor-selection-and-construction) · [Anchors](../evidence/WitnessForcedHoleColumns.anchors.json)

For each anchor, choose either orientation and any pair of distinct
signed mixed words in lexicographic order, with
$nj\ne0$ and $|n|+|j|\le3$. Generate the two new rows from those words.
Use either of them as the base row and either old row as the row whose
third entry is constructed. Use each of the same twelve words on the
chosen column twist. The two base choices use the projections to the
twists of gaps $H$ and $H-D$ for the same row triple.
There are $2\cdot66\cdot2\cdot2\cdot12=6336$
labels per anchor, with both old hole choices present in each orientation.

The exact scan checks positivity, distinctness, six equal sums after
the semi-magic permutation and cubeness of the remaining reduced
numerator and denominator on all 696 positive trials. Each ninth value
also fails a residue test by modulus 139. Counts are by label. The scan
records branch counts and retains no partial grids.
[Exact scan](../evidence/WitnessForcedHoleColumns.scan.jsonl)

The Lean theorem `in_trials` proves that each chart in the declared
word domain is represented, including both pivots and both old hole
rows. `FullWitness` requires nine positive distinct rational roots
with the forced cube and six equal sums in the actual permutation.
The kernel checks the positive counts and all six sums for each
positive trial. `no_completion` rules out `FullWitness` for every
output of a chart on the six listed anchors.
[Lean certificate](../lean/WitnessForcedHoleColumns.lean)

## Reproduce

With the script, anchor list and Lean source in `src` in the original environment,
run from the shared compute directory.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessForcedHoleColumns.py'
bin/slot /usr/bin/timeout -k 5s 160s bin/build-module WitnessForcedHoleColumns
~~~

[Pins, hashes and axiom audit](../evidence/WitnessForcedHoleColumns.kernel.log)
