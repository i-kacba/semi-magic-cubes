# Two projections at the fixed 618–619 intersection

The marked placement is `[72,678,619; r,618,e; z,115,h]` at sum
`S=549215659`. Write `A=S−618³`, `B=S−619³` and `D=A−B`.
The proposed obstruction tested here is that 675 is the only positive
shared root with eight distinct roots and a positive forced corner.
The certificates below give finite scopes for that claim.

## Difference curve

Start with `(r,h)=(178,165),(115,72),(619,618)` on `r³−h³=D`
and their images `(−h,−r)`. In each round retain the input and take
every secant and tangent from the current input. For a line
`P+td`, write the change in the diagonal cubic value as
`Lt+Mt²+Nt³`. For a secant through `P` and `P+d` the third parameter
is `L/N`. For the tangent it is `−M/N`. A step contributes an
affine point when `N≠0`. The two rounds give 24 and 128 distinct
pairs, respectively. In the final list 41 pairs have positive roots
and 38 also have positive forced value `A−r³`.

The kernel checks membership under the full two-round recurrence
and the numerator and denominator cube tests for every retained
pair. The only possible positive common roots are 678 from
`(115,72)` and 675 from `(178,165)`. The first repeats a marked
root. The second forces the rational noncube `543202659`.
[Difference certificate](../lean/WitnessRankTwoGap.lean)

## Ratio curve

For `x=r/e` and `y=h/e` with `e>0`, the section equations give
`B x³−A y³=D`. Conversely a positive ratio pair on this curve
lifts to the sections precisely when the positive scale cube
`D/(x³−y³)` has a rational cube root. The proof cancels the nonzero
factor `D` in the two original section equations.

Start with `(178/675,165/675)` and `(115/678,72/678)`.
The full weighted secant-and-tangent recurrence gives 5, 12 and 35
distinct pairs in three rounds. Ten final pairs are positive.
The kernel checks every scale and confirms that the only lifting
ratios are the two starting points. Both projections therefore
recover the same existing eight-cube control and give no nine-cube
witness. The coefficient box from R21 is separate from both scopes.
[Ratio certificate](../lean/WitnessRankTwoGapRatio.lean)
[Axiom audit](../evidence/WitnessRankTwoGapR22.kernel.log)
[Difference output](../evidence/WitnessRankTwoGap.search.jsonl)
[Ratio output](../evidence/WitnessRankTwoGap.ratio.jsonl)

## Next experiment

Use the product projection `T³=X(A−X)(B−X)` with `X=e³) and
`T=erh`. Generate secants from the two known lifts and the three
points with `T=0). A new point with `X`, `A−X` and `B−X` all
positive rational cubes would give a new common root directly.

## Reproduce

From `src` in the original environment.

See the [Lean replay instructions](../LEAN.md).
