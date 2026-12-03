# Mixed chords for the diagonal of a marked cross

The inputs are the three retained R24 rational controls
`freshControl`, `p193Control` and `r12Control`. Use each of their
four intersecting pairs of complete rows and columns. Keep the
row first and try both orders of the two remaining roots on each
line. This gives 48 placements.
[R24 controls](../lean/WitnessVaryingTradesControls.lean)
[Exact placement coverage](../lean/WitnessCrossDiagonalScope.lean)

For a placement with row `(p,a,b)) and column `(p,c,d)`, write the
remaining block as `[[x,y],[z,t]]`. The two known lines have common sum
`S`. Test the diagonal on `t³−x³=a³−d³`, then use
`y³=S−c³−x³` and `z³=S−a³−x³`. Lean verifies all six line sums with
these forced values.
[Identities and generator](../lean/WitnessCrossDiagonal.lean)

The two starting points on the difference curve are `P=(d,a)`
and `Q=(b,c)`. For each `R` in `Q, (−Q₂,−Q₁)`, take the third
intersection `M` through `P,R), the third intersection `T` of the
tangent at `M`, then the third intersections through `T,P` and
`T,R`. A coinciding chord pair uses the tangent. Retain the last
points and their signed reflections, removing duplicates within
a placement. A step without an affine third intersection contributes
no point. The scope is those three-step mixed words, with every
rational denominator they produce.

| Family | Placements | Generated diagonals | Positive diagonals | Positive forced values and seven distinct roots | At least one forced cube |
|---|---:|---:|---:|---:|---:|
| `fresh` | 16 | 128 | 38 | 34 | 0 |
| `p193` | 16 | 128 | 32 | 18 | 0 |
| `r12` | 16 | 128 | 30 | 14 | 0 |
| Total | 48 | 384 | 100 | 66 | 0 |

The exact scan tests both forced values in the 66 admissible
trials. It yields no positive nine-cube square or new eight-cube
control. The Lean certificate checks each of the 12 intersections
independently. For an unreduced forced value `N/D`, it uses the
necessary integer cube test on `ND²` from R26. This gives a
certificate even when the rational root could have a denominator.
[Search output](../evidence/WitnessCrossDiagonal.search.jsonl)
[Aggregate proof](../lean/WitnessCrossDiagonalCertified.lean)
[Pinned toolchain, source SHA-256, and axiom audit](../evidence/WitnessCrossDiagonal.kernel.log)

## Next experiment

Select crosses where the anchors `a,c` each occur on a second roster
line. Use those additional representations to generate points on
`x³+y³=S−c³` and `x³+z³=S−a³`. Intersect the two lists by exact
`x` before testing the remaining diagonal cube `x³+a³−d³`.
This looks for two compatible missing roots before imposing the
diagonal test.

## Reproduce

From `src` in the original environment with the shared lease active and the
Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1). The scan reads `WitnessVaryingTrades.enriched.jsonl`
with SHA-256
`d038b2c9308e5c1adbfeb2f60f8798f734f14faed2a11ea3c3abdfae3fc2321b`.

See the [Lean replay instructions](../LEAN.md).
