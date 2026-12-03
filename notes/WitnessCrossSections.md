# Shared coordinate from two representations on each section

Use the three retained R24 rational controls. Each has two complete
rows and two complete columns. Each of their four intersections
gives one cross with row `(p,a,b)` and column `(p,c,d)`. Put the
other intersection of the first row at `a` and that of the first
column at `c`. Both anchors then have two complete lines in the
original control. There are 12 such placements.
[R24 controls](../lean/WitnessVaryingTradesControls.lean)
[Explicit inputs and generation](../lean/WitnessCrossSections.lean)

The complementary pairs on the lines through `c` seed
`x³+y³=S−c³`. The two through `a` seed `x³+z³=S−a³`.
On each section use both orders of the two known pairs. Retain the
seeds, all affine third points of secants and tangents through
these seeds, and the affine third point of the tangent at every
point in that first list. Each list removes duplicates. The finite
scope is this one chord round followed by the terminal tangents,
with the rational denominators they produce.

Intersect the positive sections by exact equality of `x` before
testing `t³=x³+a³−d³`. Lean verifies this expression and all six
line sums. A matched pair is admissible for the diagonal test
when the eight roots are distinct and the missing value is positive.

| Family | Placements | Points per side | Positive points per side | Shared positive coordinates | Admissible matches |
|---|---:|---:|---:|---:|---:|
| `fresh` | 4 | 80 | 28 | 8 | 4 |
| `p193` | 4 | 80 | 40 | 8 | 4 |
| `r12` | 4 | 80 | 36 | 8 | 4 |
| Total | 12 | 240 | 104 | 24 | 12 |

Each placement has exactly two matches. The first is `x=p`,
which repeats the pivot. The second is the opposite intersection
of the input control. The certificate identifies its eight-root
support and its positive noncube diagonal with the original
control, so these reproduce three controls in four placements
each. The search gives zero full witnesses and zero new controls.
[Search output](../evidence/WitnessCrossSections.search.jsonl)
[Exact classification and eight-cell checks](../lean/WitnessCrossSectionsCertified.lean)
[Source SHA-256 and axiom audit](../evidence/WitnessCrossSections.kernel.log)

## Next experiment

At each anchor replace the second core representation by an
attachment from the enriched R24 roster where one exists. Keep
the original first representation and generate mixed secants
with the attachment. Intersect the two lists by exact positive
`x` after removing the two common seed matches already checked.

## Reproduce

From `src` in the original environment with the shared lease active and the
Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1). The scan uses `WitnessVaryingTrades.enriched.jsonl`,
SHA-256 `d038b2c9308e5c1adbfeb2f60f8798f734f14faed2a11ea3c3abdfae3fc2321b`.

See the [Lean replay instructions](../LEAN.md).
