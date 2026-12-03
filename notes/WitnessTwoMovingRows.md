# R70 witness search with two moving rows

The next twelve pencil rectangles after the R69 anchor give 38,016
labels and 721 positive trials with eight distinct roots and a distinct
positive forced ninth value. All 721 ninth values are rational noncubes.

## Anchor selection and construction

Use the height-8 slope and height-10 parameter pencil from the catalogue.
Omit seed rectangles already scanned and rectangles of largest root at most
4000. Sort the primitive rectangles by their largest root, then by the
canonical taxicab tuple. The checkpoint covers the first 350 of 512, and
R69 uses the next. R70 uses positions 352–363, whose largest roots run from
1,133,441 to 1,283,979. The saved inputs give the two pencil parameters for
each rectangle. Lean checks the twelve distinct anchor rectangles and
their cube identities. Catalogue selection uses the existing enumerator.
[Catalogue checkpoint](witness_search.md#16-round-10-the-remaining-specializations-streaming-row-classes-a-kernel-box-on-a-twisted-cubic) · [Anchors](../evidence/WitnessTwoMovingRows.anchors.json)

For either orientation of an anchor, start from the two marked points on
the twist for its first gap. Generate two new rows $(r,s)$ and $(g,h)$
from two different words $nP+jQ$ with $nj\ne0$ and $|n|+|j|\le3$.
Keep the rows in lexicographic word order and discard nonpositive or
repeated roots. Their two columns mark the moving twist of gap
$D=g^3-r^3=h^3-s^3$. A word in the same coefficient domain on that
twist gives the third column entries $v,w$. Either original anchor
row $(k,l)$ supplies the two known entries in the row with the hole.

~~~text
 r^3   s^3   v^3
 k^3   l^3    W
 g^3   h^3   w^3
~~~

Here $W=v^3+k^3-r^3$. The twelve words give 66 distinct ordered-by-word
pairs, twelve column choices, two orientations and two hole-row choices.
The scan checks positivity and distinctness, the six sums after
the semi-magic permutation, and exact cubeness of the reduced numerator
and denominator of $W$ on every positive trial. Every such trial also
fails a residue test by modulus 139. Counts are by label.
[Exact scan](../evidence/WitnessTwoMovingRows.scan.jsonl)

Lean proves equivalence between membership in the word-pair list and the
stated coefficient conditions with lexicographic order. The theorem
`no_completion` quantifies over each listed rectangle, both orientations,
every word triple in the domain, and each output of the column construction.
For every positive output it proves six equal sums and rules out any
rational root of $W$ by the necessary cube residue tests. Coefficients and
anchors outside this scope remain open.
[Lean certificate](../lean/WitnessTwoMovingRows.lean)

## Effect of the hole row

The two positive controls share the transposed first anchor, first words
$(-1,2)$ and $(2,-1)$, and column word $(1,-1)$. Their two new complete rows
are identical. Choosing between the two original rows therefore preserves the
second twist and the column word, while shifting the forced value by the
difference of the two anchor base cubes. One choice passes the first
fourteen residue tests and fails at 139. The other fails at 7. Both have
six equal sums and a forced noncube. This pair rules out the hypothesis
that the moving twist and column word determine the ninth residue profile
independently of the hole row.

## Reproduce

With the script, anchor list and Lean source in `src` in the original environment,
run from the shared compute directory.

~~~sh
bin/slot /usr/bin/timeout -k 5s 110s sh -c 'cd src && python3 -B WitnessTwoMovingRows.py'
bin/slot /usr/bin/timeout -k 5s 160s bin/build-module WitnessTwoMovingRows
~~~

[Pins, hashes and axiom audit](../evidence/WitnessTwoMovingRows.kernel.log)
