# Finite lifts of fixed-matching score profiles

R49 uses the strict score family `(1,2x,2y)` and `(x,y,4)`
with `x³+y³=9`. The earlier work gives the positive real
chamber and the nontorsion calculation. The explicit points
`P,2P,3P` in that calculation are outside the strict interval.
R47 searches exact ties, where two scores of one parity agree.
R46–R48 search additive cube-difference curves. This search
uses the strict score family and the physical lift equations.
[Earlier score family](WholeSquareScoreDoubleBranch.md)
· [Strict chamber](WholeSquareStrictSquareMarks.md)

## The fixed-matching chart

For positive `m,n,x,y`, the two score triples
`(1,mx,ny)` and `(x,y,mn)` have equal products. Their cube
sums agree precisely when

\[ (m^3-1)x^3+(n^3-1)y^3=(mn)^3-1. \]

The ordered anchor chart uses the four quotient roots
`(1/x,1/n,y/(mx),1/(mn))` in row-major order. Indeed the
normalized products for quotient roots `(a,b,c,d)` are
`(ad,b,c)` and `(a,d,bc)`. The common multiplier for the
assigned scores is `1/(mnx)`.

Let `L,M,N,P` be one minus the cubes of these four quotients.
The score equation gives `LP=MN`. With `k=N/L`, the four
reciprocal axial cubes must be

\[ 1-t,\qquad 1-kt,\qquad 1-L/t,\qquad 1-M/t. \]

The two axis pairs therefore have complement ratios `k` and
`M/L`. These formulas also apply to the selected non-native
labels of the R48 controls. When all four values are positive
rational cubes, their reciprocal roots and the four quotient
roots reconstruct the grid. The scan then checks all nine
values and passes any distinct positive result through the
semi-magic permutation.
[Score identities and fibre necessity](../lean/WitnessScoreFibres.lean)
· [Physical reconstruction](WholeSquareRectangleTorus.md)

## Mordell orbit and catalogue joins

Take the first 16 positive multiples of `(36,108)` on
`Y²=X³−34992`. Invert the Mordell chart using
`x=(324+Y)/(6X)` and `y=(324−Y)/(6X)` and identify the
swap from changing the sign of `Y`. Only multiples 6 and 13
give `1<x<y<2` after sorting. Each supplies the two possible
choices of `x` in the anchor quotient `1/x`, with the axes
labelled so that `1/n=1/2` is the upper-right quotient.

Use every full sorted R46 axis and both full axes from every
R48 strip. In the strict chart, `0<L<M` follows from
`1<x<2`, and `k=9/8`. Thus the normalized pivot is the
least root on both axes and the two complements on each axis
are increasing. A sorted catalogue triple `u<v<w` supplies
the pair `(1-(u/v)^3,1-(u/w)^3)` at any common scale.
The Python catalogue has 401 distinct sorted input triples.
Neither complement ratio of any of the four quotient shapes
matches a catalogue axis.
[Orbit coverage](../lean/WitnessScoreFibresBase.lean)
· [Catalogue coverage and exact exclusion](../lean/WitnessScoreFibresCatalogue.lean)

For the same four shapes, test the positive fibre parameters
with `t=1-a³`, `0<a<1`, and reduced `den(a)≤64`. Here
`M=7/8`, `k=9/8`, and positivity requires `1/9<a³<1/8`.
This leaves 23 parameters. Two more come from the orbit
coordinates `z` with `8<z³<9`, taking `t=1-1/z³`.
The 25 parameters per shape give 100 positive trials.
Of these, 92 have one cubical reciprocal axis and eight
have two. All fail the four-axis test.
[Bound and exhaustive tests](../lean/WitnessScoreFibresBase.lean)

## Matching curves fitted to the R48 control

Use the original and moved-hole arrays of the retained R48
example. In each, place the hole in the first interior column
and retain pivot root 74. Let `b,d` be the two known quotients
in the other interior column. Set `m=b/d` and `n=1/b`, so
the fixed quotients in the score chart are precisely `b=1/n`
and `d=1/(mn)`. Fix `t` by the first nonpivot root on the
vertical axis of that labelled array. The entire vertical axis
and one horizontal root are marked by the example.
[R48 roots and positions](../lean/WitnessReverseHoleControl.lean)

On each weighted score cubic start at the two rational sections
`(n,1)` and `(1,m)`. Take two rounds of affine third intersections
with tangents at coincident inputs. Remove the two sections and
identify equal outputs. These are score cubics with coefficients
from the retained physical roots. Each gives ten fresh points.
The first marking gives three positive score pairs and the second
four. Each has one positive four-axis radicand tuple at its fixed
`t`. The three marked reciprocals are cubes in each tuple. The
fourth fails the exact cube test, so no complete grid or new
eight-cell control results.
[Exact source curves, finite scope and exclusion](../lean/WitnessScoreFibresMarked.lean)
· [Exact scan](../evidence/WitnessScoreFibres.scan.jsonl)

## Reproduction

Run from `src` in the original environment under the shared lease at Formal
Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
with Lean 4.33.1.

See the [Lean replay instructions](../LEAN.md).

[Pinned kernel, SHA-256 and `#print axioms`](../evidence/WitnessScoreFibres.kernel.log)
