# Joining rows from consecutive cube differences

For each integer `1 ≤ b ≤ 2048` except the archived anchor 618,
take `D = (b+1)³−b³`. For every positive integer representation
`D=(x+d)³−x³`, the separation `d` divides `D` and `d³≤D`.
The quotient determines `x` through
`4(D/d)−d²=3(2x+d)²`. A returned root pair must satisfy the
original cube equation. This covers positive integer pairs
with no additional bound on either root.

For every triple of representations, sort the lower roots and
choose each pair `a<z` of lower roots. An independent pair of
representations with lower roots `x<y` can align to those two
columns precisely when `y/x=z/a`. Multiply its roots by `a/x`
and add the resulting common cube shift to the unused lower
root's cube. In the R31 checkpoint an oriented rectangle
`1+W³=U³+V³` supplies lower roots `1,V` with upper roots
`U,W` when `U,V>1`. Its pair joins by the same ratio test.
[R31 checkpoint and exact graph](WitnessTaxicabGraph.md)

The scan covered 2,047 gaps and 2,102 positive representations.
Fifty-two gaps had multiple representations. Exactly three
had three representations, and these were all the triples.

| `b` | `(x,x+d)` |
|---:|:---|
| 33 | (2,15), (9,16), (33,34) |
| 225 | (17,54), (24,55), (225,226) |
| 456 | (47,90), (66,97), (456,457) |

These three rosters also occur in the existing catalogue below
`10,000,000`. The ratio joins use the independent second-gap
roster and the R31 graph. [Earlier catalogue](../lean/SparseGapCompletion.lean)

Each of the nine ratios found exactly one pair, from its own
triple. None occurred in the saved R31 graph. For every match
the program formed the forced ninth value, calculated all six
sums and checked positivity and distinctness. The third row
reproduced the second row in every case. The experiment yielded
zero eight-cell controls and zero full witnesses.

Lean proves the divisor and square-root reconstitution
complete, checks the roster in 64 blocks of 32 consecutive
indices, and identifies the only matches for every ordered
two-column choice. The archived graph check uses the exact
R31 edge certificate. The self-match proof also shows that
the forced cell equals the corresponding upper root's cube.
[Finite certificate](../lean/WitnessGapJoinCertified.lean)
[Scan](../evidence/WitnessGapJoin.scan.jsonl)
[Pin, SHA-256 and axioms](../evidence/WitnessGapJoin.kernel.log)

## Seed above the archived cutoff

Continue the consecutive-gap generator from `b=2049` until
the first gap with three representations. Every `b` through
2240 has at most two. At `b=2241` the gap is `15,072,967` and
its full positive integer roster is `(188,279),(225,298),(2241,2242)`.
The ratios `225/188`, `2241/188`, and `249/25` gave zero matches
against all saved pairs from the first experiment and the R31
graph. The new primary scan covers `2049 ≤ b ≤ 2241`. Its
secondary inputs are the original roster and graph.
[Fresh certificate](../lean/WitnessGapJoinFresh.lean)
[Fresh scan](../evidence/WitnessGapJoinFresh.scan.jsonl)

## Next experiment

Index the upper-root ratios of the saved pairs and intersect
them with the lower-root ratios of the triples. A match puts
the prospective third row below the common row, using
`−D/x₀³` where `x₀` is the matched upper root used for scaling.
The same forced-cube test applies. Matching a triple's upper
row to an independent pair also lets the pivot range over both
known rows while using the saved rosters.

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1). Reuse the saved R32 data if available.

See the [Lean replay instructions](../LEAN.md).
