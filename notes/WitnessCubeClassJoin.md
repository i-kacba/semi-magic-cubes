# Chords between distinct points on common cube-difference curves

R46 uses the three column pairs of each of the 59 R44 line profiles
and all horizontal and vertical pairs of 68 saved eight-cube grids.
The 68 are the 60 records in the corner archive, the published
grid and its secant variant, and the two controls each from R34,
R35 and R39. Each full line supplies three pairs with a third root
attached. A two-root line supplies one point for chord generation.
The Python input checks positivity, distinctness, the additive
identities and the exact noncube in the open cell for each grid.
Each axis line is sorted before extracting pairs.
[R44 catalogue](WitnessIndependentAxes.md)
· [Corner archive](../evidence/witness_search_eight_cube_examples.jsonl)
· [Eight-cube inputs](../lean/WitnessCubeClassJoinControls.lean)

For a mark `(Y,X)` with gap `d=Y³−X³>0`, choose a representative
`D` and a positive rational `s` with `s³d=D`. Use `(sY,sX)`
on `E_D` and multiply the third root by `s`, when present.
The signatures at `7,13,19,31,37,43,61,67,73,79` consist of the
valuation modulo three and the leading unit raised to `(p−1)/3`
modulo `p`. Both quantities are invariant when two positive
integral gaps differ by a rational cube. The Python grouping
checks the exact scale within each signature bucket.
[Class-invariance proof](../lean/WitnessCubeClassJoin.lean)

## Finite scope and duplicate filter

At each `D`, identify identical normalized points and choose
the lexicographically ordered representative of each pair of
distinct points `P,Q`. Use the chord through `P,Q` and through
`P,−Q`, where `−(Y,X)=(−X,−Y)`. A zero coefficient of the cubic
term gives no finite output. Test the reflected third intersection
and its reflection. This generator takes one chord between
distinct listed marks. R45 iterated a tangent followed by chords
anchored at a single mark. The R46 output can coincide with a
previously seen point, which still receives any applicable offset
from the current class.

For each positive candidate `(y,x)` and attached third-root
offset `e=Z³−X³` in the same normalization, check `x³+e`.
Testing each distinct `(candidate,e)` once preserves all profiles.
Even when the candidate point is already known, a cubical
completion is a repeated line only if the same point and offset
are attached to the same group. Equality of cubes then fixes the
third root. The full joins use equal adjacent and outer cube gaps
after rational scaling, followed by the standard semi-magic
permutation, positivity, distinctness and the six sums.
[Pair and reflection enumeration](../lean/WitnessCubeClassJoinScope.lean)

## Results

There are 1,129 marked pair occurrences in 545 cube classes.
Of those classes, 392 contain two or more distinct normalized
points. Among those, 380 have no R45 mark and 12 contain marks
from both R44 and the eight-cube inputs. Their 1,316 sum and
difference chords give 815
distinct tests with positive selected roots and positive forced
third value. Exactly 260 tests have a rational cube in that
third cell. Each already occurs with the same offset in its
class. There are zero new lines and zero grid joins involving
a new line.
[Exact scan](../evidence/WitnessCubeClassJoin.scan.jsonl)
· [Class assignments](../evidence/WitnessCubeClassJoin.groups.jsonl)

`index_cover` checks that the grouped marks are precisely the
indexed archive. `equivalent_sources` places every pair of
same-class marks in one checked group, using exact scales and
the distinct signatures of group representatives. `only_saved_lines`
proves that every positive completion from either signed chord
and any attached offset is a saved line. Thus the finite
exclusion applies before the join, at arbitrary rational root
height for the forced cell. The scope is the stated archive
and the two chords per pair.
[Coverage and exclusion](../lean/WitnessCubeClassJoinCertified.lean)
· [Pinned kernel, SHA-256 and axioms](../evidence/WitnessCubeClassJoin.kernel.log)

## Reproduction

From `src` in the original environment with the shared lease active and Formal
Conjectures pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).
