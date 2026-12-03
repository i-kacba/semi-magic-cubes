# Product projection at two marked crossings

For the marked root placement `[a,b,c; r,p,e; z,d,h]` of cube sum
`S`, take `A=S−p³` and `B=S−c³`. The two section equations give
`T³=X(A−X)(B−X)` with `X=e³` and `T=erh`. A point of this curve
lifts to positive rational `e,r,h` precisely when all three factors
are positive rational cubes. The ninth value is `S−a³−r³`. The two
marked lines and the two section equations force all six sums at that
value. [Projection and lift](../lean/WitnessProductProjection.lean)
[Line sums](../lean/WitnessProductProjectionSearch.lean)

## Declared generation

The two configurations have the following marked roots.

- `S=549215659`, with `(a,b,c,p,d)=(72,678,619,618,115)` and
  `(r,e,h)=(178,675,165)`.
- Boyer's `S=241801435`, with `(a,b,c,p,d)=(165,619,51,162,72)`
  and `(r,e,h)=(115,618,178)`. This swaps the first and last rows
  of the published configuration. [Boyer's source](http://www.multimagie.com/English/SquaresOfCubes.htm#3x3)

The initial list contains the three points with `T=0` and the two
marked lifts at `X=e³,b³`. Each round retains the input, includes the
affine intersection of the tangent at `[1:1:0]`, and adds the points
from lines of direction `(1,1)` through each input point. It also
includes the third affine intersection from each pair of input
points, with a tangent for a repeated point. For an affine line the
third-point formulas omit vanishing cubic leading terms. For lines
of direction `(1,1)` the quadratic formula omits vanishing quadratic
terms. The certificate covers exactly this recurrence for two rounds.
[Membership theorem](../lean/WitnessProductProjection.lean)

## Results

Both experiments give 20 distinct affine points after one round and
116 after two. In the final lists, 38 and 34 points have three positive
factors, respectively. Lean checks that in each list only the two
marked abscissae have any rational cubic factor.

- The first configuration gives `e=675` and `e=678`. Their ninth values
  are `543202659` and `547321536`. The latter repeats the marked root.
- Boyer's configuration gives `e=618` and `e=619`. Their ninth values
  are `235788435` and `236936062`. The latter repeats the marked root.

Lean verifies the six line sums and the rational noncube obstruction
for all four values. No new eight-cube grid or full witness occurred
in these lists. [Exact coverage and controls](../lean/WitnessProductProjectionSearch.lean)

## Common scale controls

The product condition allows three positive noncubes in one rational
cube class. The final lists contain 10 such points for the first
configuration and 6 for Boyer's. For such points `(A−X)/X` and
`(B−X)/X` have rational cube roots, so the ratios between the three
roots already exist. The remaining scale `X` fails the rational cube
test. Each list contains a first-round example with both ratios given
explicitly and all three noncube checks certified in Lean. These
controls refute the claim that positivity and a common cube class on
the product curve already suffice to lift to the marked grid.
[Control proofs](../lean/WitnessProductProjectionSearch.lean)
[Axiom audit](../evidence/WitnessProductProjectionR23.kernel.log)
[First output](../evidence/WitnessProductProjection.rank_two.jsonl)
[Boyer output](../evidence/WitnessProductProjection.boyer.jsonl)

## Reproduce

From `src` in the original environment.

See the [Lean replay instructions](../LEAN.md).
