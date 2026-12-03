# Independent scaling of two rational line profiles

R44 takes the 59 positive line profiles of R43 as a single pool.
Each profile supplies the root ratios of `(u,u+1,u+1+r)`. Each of
its three positions can be the intersection. Divide the other two
roots by the pivot root and keep them in their original increasing
order. This gives 177 distinct keys. The search pairs any two keys
from the pool. It includes pairs within either system, between
systems 13 and 14, and between either of the source axes. The choice
of horizontal and vertical roles is free.
[R43 source profiles](WitnessCommonScaleJoin.md)

## Independent normalization and coverage

Suppose the two selected arms have positive pivot cube values
`s₁,s₂` before alignment. The second arm's multiplier is forced
to be `s₁/s₂`. Dividing the aligned values by `s₁` gives pivot 1
and arm roots `A=(1,a₁,a₂)`, `B=(1,b₁,b₂)). The four forced
values are `aᵢ³+bⱼ³−1`, for `i,j ∈ {1,2}`. No common scale
between the source arms is imposed.

`every_cross_maps` applies to a cube-additive array with a
horizontal and vertical line each proportional to one of the
input profiles, with independent proportionality constants.
It maps the array to the two keys at the actual shared
positions. Equal keys would repeat a root on the two arms.
Exchanging the keys transposes the additive array and preserves
all four cube tests, so there are exactly `177·176/2=15576`
unordered pairs to test. The standard reshuffling gives all
six equal sums for the cube-value array.
[Normalization, transposition, and witness map](../lean/WitnessIndependentAxes.lean)

## Exact tests

For `a=A/B` and `b=C/D` in reduced form, multiply the forced
value by `(BD)³`. Its integer numerator is
`A³D³+B³C³−B³D³`. Every rational cube forced value gives an
integer cube numerator. This necessary condition works even
when a root denominator is divisible by the test modulus.
The kernel verifies the cube residue masks, the complete
encoding of the 177 keys, and every unordered pair in eight
bounded row blocks.

The moduli `7,9,13,19,31,37,43` leave 296 candidate pairs for
four simultaneous cubes. After the additional moduli
`61,67,73,79,97` the survivor counts are `88,45,15,4,0`.
Thus every pair has a forced cell that fails a necessary
cube residue condition. `no_grid` excludes every grid in
the stated independent-scale scope, with unrestricted
positive rational proportionality constants.
[Residue table and source certificate](../lean/WitnessIndependentAxesData.lean)
· [Exhaustive exclusion](../lean/WitnessIndependentAxesCertified.lean)

The exact scan also checks positivity and distinctness. It has
5,849 nonpositive arrays, 9,719 positive distinct arrays with
zero cubical forced cells, and eight positive distinct arrays
with three cubical forced cells. The eight arrays are the two
previously saved controls under changes of pivot and orientation.
Each fails the fourth forced cell. They give no new eight-cell
configuration or full witness.
[Scan and pivot provenance](../evidence/WitnessIndependentAxes.scan.jsonl)

## Reproduction

Run in the original environment from `src` under the shared slot at Formal
Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).

[Kernel, pin and SHA-256](../evidence/WitnessIndependentAxes.kernel.log)
