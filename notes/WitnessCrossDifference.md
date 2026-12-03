# Anchored chords on the off-diagonal difference curve

Use the 12 crossed placements of R28, four for each of the three
retained R24 rational controls. Write the fixed row as `(p,a,b)`,
the fixed column as `(p,c,d)), and the missing block as
`[[x,y],[z,t]]`. The two section equations require
`y³−z³=a³−c³`. Its three chosen seeds are `(a,c)`, `(d,b)`, and
the opposite pair `(y₀,z₀)` from R28.
[Existing placements](WitnessCrossSections.md)

Start with all three seeds and their signed reflections
`(y,z) ↦ (−z,−y)`. Retain them and every affine third
intersection through two of these six points. A repeated point
uses the tangent. Retain the resulting first list and take one
more step between any point in that list and either `(a,c)`
or its signed reflection. Remove duplicates at each stage.
The scope is those two lists, with every denominator they produce.
[Generator and curve identities](../lean/WitnessCrossDifference.lean)

For positive `y,z` the two sections force the same value
`X=S−c³−y³=S−a³−z³`. Test whether positive `X` is a rational
cube. If its root completes eight positive distinct roots, check
the six sums and the diagonal `T=X+a³−d³`.

| Family | First list | Final list | Positive pairs | Positive X | Cubic X | Eight distinct roots and positive T |
|---|---:|---:|---:|---:|---:|---:|
| `fresh` | 96 | 200 | 64 | 48 | 8 | 4 |
| `p193` | 84 | 144 | 42 | 22 | 8 | 4 |
| `r12` | 96 | 188 | 60 | 40 | 8 | 4 |
| Total | 276 | 532 | 166 | 110 | 24 | 12 |

Counts are summed over the four placements of each control.
For each placement the only positive lifts are `(d,b)` with
`x=p` and `(y₀,z₀)` with `x=x₀`. The former repeats the
pivot. The latter recovers the input control and its positive
noncube diagonal, under the same placement as R28.
The search yields zero full witnesses and zero new controls.
[Search output](../evidence/WitnessCrossDifference.search.jsonl)
[Exact classification, recovered examples and exclusion](../lean/WitnessCrossDifferenceCertified.lean)
[Pinned toolchain, SHA-256, and axiom audit](../evidence/WitnessCrossDifference.kernel.log)

## Next family

Build an independent catalogue of rational taxicab rectangles
from parametrized equalities, beginning with Reznick's binary
sextic identities. Orient each positive rectangle around a
chosen corner and scale that corner to 1. Its adjacent root
ratios `u,v` give an edge in a bipartite graph when the
opposite value `u³+v³−1` is a positive rational cube. Look for
four edges on two distinct ratios on each side, then test the
resulting nine roots and apply the additive-to-semi-magic
permutation. This builds the shared edges from independent
rectangles without fixing one of the R24 crosses.
[Reznick's identities](https://arxiv.org/abs/2002.00888)
[Additive-grid equivalence](../lean/AdditiveGrid.lean)

## Reproduce

From `src` in the original environment with the shared lease active and the
Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1). The scan uses `WitnessVaryingTrades.enriched.jsonl`,
SHA-256 `d038b2c9308e5c1adbfeb2f60f8798f734f14faed2a11ea3c3abdfae3fc2321b`.

See the [Lean replay instructions](../LEAN.md).
