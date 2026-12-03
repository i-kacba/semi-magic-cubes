# Four normalized taxicab rectangles

A positive identity `e³+w³=u³+v³` with four distinct roots
contributes the edge `(u/e,v/e)` to a bipartite graph. Use each
root as the pivot `e` and both orderings of its adjacent roots.
The two edge labels determine the opposite cube
`(w/e)³=(u/e)³+(v/e)³−1`.

A witness in this construction needs two left ratios and two
right ratios with all four joins. The four forced opposite
roots, the four ratios, and the common pivot 1 give an additive
grid when they are positive and pairwise distinct. Clear the
root denominators and use `toSquare_eq` to read the semi-magic
square. [Additive-grid equivalence](../lean/AdditiveGrid.lean)

## Exact scope and result

Use the three signed identities from (1.2) and (1.14) in
Reznick's presentation of Narayanan's sextics. Substitute
`λ=m/n` with `(m,n) ∈ {(2,1),(3,1),(3,2),(4,1),(4,3)}` and
`1 ≤ p ≤ 12`, `−12 ≤ q ≤ 12`, `gcd(p,|q|)=1`. Multiply all
roots by `n⁴` before splitting the signed template. A template
contributes only if it has exactly two positive and two negative
terms with four distinct absolute values. Use all eight
orientations for each surviving template occurrence.
[Reznick](https://arxiv.org/html/2002.00888v1)
[Formulas and generator](../lean/WitnessTaxicabGraph.lean)

| Quantity | Count |
|---|---:|
| Parameter points | 915 |
| Surviving rectangle occurrences | 890 |
| Oriented occurrences | 7,120 |
| Distinct left ratios | 1,776 |
| Distinct edges | 1,776 |
| Paths of three edges with distinct vertices | 0 |
| Four-edge cycles | 0 |

Every left ratio has at most one right neighbor. Swapping the
two ratios preserves membership, so every right ratio also has
at most one neighbor. This excludes the four-rectangle witness
and an eight-cell control with three of those four rectangles
already complete. The certificate concerns the stated parameter
list and the rectangle orientations generated from it.

Lean checks the 15 parameter blocks against a table of exact
rational keys. Every table entry independently checks its
source parameter and orientation index. The checked bucket
invariant bounds the degree, and `accepted_exact` identifies
table membership with generated edge membership in both
directions. `no_four_rectangles` applies this bound to four
positive joins with two distinct right ratios.
[Finite certificate](../lean/WitnessTaxicabGraphCertified.lean)
[Search output](../evidence/WitnessTaxicabGraph.search.jsonl)
[Input pin, SHA-256 and axiom audit](../evidence/WitnessTaxicabGraph.kernel.log)

## Next experiment

Start with an integer difference of two consecutive positive
cubes, `D=(b+1)³−b³`, over an explicitly new range of `b`.
Enumerate the positive divisors `d` of each `D` and solve
`4D/d−d²=3(2x+d)²` for positive integer `x` to recover every
positive integer representation `D=(x+d)³−x³` for those
differences. Three representations with six distinct roots
give two complete rows of an additive grid. Two representations
from an independent difference give a possible third row.
Align two lower roots by their exact ratio and require different
normalized shifts `D/x₀³`, where `x₀` is the lower root used
for scaling. Check the forced ninth cube and all six sums.
The archived difference `619³−618³` already has three
representations and can check the enumeration on a known input.
[Archived representations](WitnessRankTwoGap.md)

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1). Reuse the saved data checkpoint when available.

See the [Lean replay instructions](../LEAN.md).
